/-
`LeanRs.Certify` — a Lean-facing surface for checking declarations with the
[nanoda](https://github.com/ammkrn/nanoda_lib) kernel instead of (or alongside)
Lean's built-in one, from inside a `.lean` file.

Two entry points bind to the Rust host (`lean_rs_certify_env_*`), which
marshals the requested declarations off the environment straight into nanoda's
structures and type-checks them:

* the `@[nanoda]` attribute certifies the declaration it is applied to, and
* the `#certify_module` command certifies every declaration in the file.

Because these run during elaboration (interpreted), this module must be
`precompileModules := true` so the interpreter can dispatch the `@[extern]`
calls into the linked Rust symbols.

`@[nanoda]` fires after the declaration is added, so on its own it is an
independent second opinion on top of the Lean kernel. To make nanoda the *sole*
checker — the kernel swap — turn the built-in kernel off for the declaration and
let nanoda stand in:

```lean
import LeanRs
set_option debug.skipKernelTC true   -- Lean's `addDecl` checks nothing …

@[nanoda] def foo : Nat := 5          -- … nanoda checks `foo` instead
#certify_module                        -- or check the whole file at once
```
-/
import Lean

namespace LeanRs.Nanoda

open Lean Lean.Elab.Command

/-- Certify `name` and its dependency closure with the nanoda kernel, against a
realized snapshot of `env`. `Except.error` carries nanoda's rejection message. -/
@[extern "lean_rs_certify_env_name"]
opaque certifyEnvName (env : @& Environment) (name : @& Name) : IO (Except String Unit)

/-- Certify every module-local declaration of `env` (and their closures) with
the nanoda kernel; the `Nat` is the number of declarations checked. -/
@[extern "lean_rs_certify_env_module"]
opaque certifyEnvModule (env : @& Environment) : IO (Except String Nat)

initialize registerBuiltinAttribute {
  name := `nanoda
  descr := "verify this declaration with the nanoda kernel \
            (pair with `set_option debug.skipKernelTC true` to make nanoda the sole checker)"
  add := fun decl _stx _kind => do
    match ← certifyEnvName (← getEnv) decl with
    | .ok _      => pure ()
    | .error msg => throwError "nanoda rejected `{decl}`:\n{msg}"
}

/-- Certify every declaration in the current file with the nanoda kernel,
reporting the count on success and erroring (with nanoda's message) on the first
rejection. -/
elab "#certify_module" : command => do
  match ← certifyEnvModule (← getEnv) with
  | .ok n      => logInfo m!"nanoda certified {n} declarations"
  | .error msg => throwError "nanoda rejected the module:\n{msg}"

end LeanRs.Nanoda
