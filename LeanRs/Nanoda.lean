/-
`LeanRs.Nanoda` — a per-command frontend stepper, so a Rust host can drive
elaboration one command at a time and certify each command's declarations with
an external kernel (nanoda) *between* commands.

Lean's `Frontend.processCommands` runs a whole module in one go; the built-in
C++ kernel checks each declaration as the elaborator adds it. To swap the kernel
out per declaration we regain control between commands: this module reimplements
the body of `Frontend.processCommand` over an explicit `StepState` value that
crosses the FFI boundary. The host loops — `stepNext`, read the environment,
certify the new declarations, repeat.

Everything here is a plain `def` (no `@[extern]` callback into the host), so the
Rust side invokes these through the IR interpreter without the module needing to
be precompiled. The host holds `StepState` as an opaque object and reads `done`,
`hasErrors`, and the environment from it by field offset.

`debug.skipKernelTC` is expected to be set in the `opts` passed to `stepStart`,
so the built-in kernel checks nothing and the host's external kernel is the sole
checker.
-/
import Lean

namespace LeanRs.Nanoda

open Lean Lean.Elab Lean.Elab.Command Lean.Parser

/-- Everything needed to resume the frontend loop after handing control back to
the host. Field order is load-bearing: the host reads `cmdState` (field 2) and
the two `Bool`s by offset. -/
structure StepState where
  inputCtx    : Parser.InputContext
  parserState : Parser.ModuleParserState
  cmdState    : Command.State
  /-- `true` once a terminal command (end of input) has been processed. -/
  done        : Bool
  /-- `true` if the message log holds any error (parse or elaboration). -/
  hasErrors   : Bool

/-- Parse the source's `import` header, load the imported modules, and build the
initial command state — the stepwise analogue of the header phase of
`runFrontend`. `opts` should carry `debug.skipKernelTC := true`. -/
@[export lean_rs_nanoda_step_start]
def stepStart (input : @& String) (opts : @& Options) (fileName : @& String)
    (mainModule : @& Name) : IO StepState := do
  let inputCtx := Parser.mkInputContext input fileName
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header opts messages inputCtx (mainModule := mainModule)
  return {
    inputCtx, parserState
    cmdState := Command.mkState env messages opts
    done := false
    hasErrors := messages.hasErrors
  }

/-- Parse and elaborate the next command, mirroring `Frontend.processCommand`.
On return `cmdState.env` holds the declarations this command produced (the
built-in kernel ran under `debug.skipKernelTC`, checking nothing), ready for the
host to certify. Idempotent once `done` is set. -/
@[export lean_rs_nanoda_step_next]
def stepNext (s : StepState) : IO StepState := do
  if s.done then
    return s
  let cmdState := s.cmdState
  let scope := cmdState.scopes.head!
  let pmctx : Parser.ParserModuleContext := {
    env := cmdState.env, options := scope.opts
    currNamespace := scope.currNamespace, openDecls := scope.openDecls
  }
  let cmdPos := s.parserState.pos
  let (cmd, parserState, messages) :=
    Parser.parseCommand s.inputCtx pmctx s.parserState cmdState.messages
  let cmdCtx : Command.Context := {
    cmdPos, fileName := s.inputCtx.fileName, fileMap := s.inputCtx.fileMap
    snap? := none, cancelTk? := none
  }
  let cmdState ← match (← EIO.toIO' ((elabCommandTopLevel cmd cmdCtx).run { cmdState with messages })) with
    | .error e => throw <| IO.userError s!"internal elaboration error: {← e.toMessageData.toString}"
    | .ok (_, cmdStateNew) => pure cmdStateNew
  return {
    s with
    parserState, cmdState
    done := Parser.isTerminalCommand cmd
    hasErrors := cmdState.messages.hasErrors
  }

/-- Print every accumulated diagnostic to stderr, the way `runFrontend` reports
them. Called by the host when the loop finishes or stops on error. -/
@[export lean_rs_nanoda_step_report]
def stepReport (s : @& StepState) : IO Unit := do
  for msg in s.cmdState.messages.toList do
    IO.eprint (← msg.toString)

end LeanRs.Nanoda
