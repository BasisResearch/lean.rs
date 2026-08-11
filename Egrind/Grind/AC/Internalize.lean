/-
Vendored from Lean toolchain v4.29.1:
  src/lean/Lean/Meta/Tactic/Grind/AC/Internalize.lean
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura

egrind M3 vendoring (AC solver). Changes: module keywords dropped; namespace → `Egrind.Grind.AC`;
the `AC.DenoteExpr` import and its `trace[grind.ac.internalize]` line dropped (grind, also loaded,
owns that public `Seq.denoteExpr`/trace class). `reify` and `internalize` are carried UNCHANGED.
-/
import Egrind.Grind.AC.Util

open Lean Meta
open Lean.Meta.Sym (isSameExpr)

namespace Egrind.Grind.AC

private def isParentSameOpApp (parent? : Option Expr) (op : Expr) : GoalM Bool := do
  let some e := parent? | return false
  unless e.isApp && e.appFn!.isApp do return false
  return isSameExpr e.appFn!.appFn! op

partial def reify (e : Expr) : ACM Grind.AC.Expr := do
  if let some (a, b) ← isOp? e then
    return .op (← reify a) (← reify b)
  else
    return .var (← mkVar e)

def internalize (e : Expr) (parent? : Option Expr) : GoalM Unit := do
  unless (← getConfig).ac do return ()
  unless e.isApp && e.appFn!.isApp do return ()
  let op := e.appFn!.appFn!
  let some id ← getOpId? op | return ()
  if (← isParentSameOpApp parent? op) then return ()
  ACM.run id do
    if (← getStruct).denote.contains { expr := e } then return ()
    let e' ← reify e
    modifyStruct fun s => { s with
      denote := s.denote.insert { expr := e } e'
      denoteEntries := s.denoteEntries.push (e, e')
      recheck := true -- new equalities may be found by normalization
    }
    addTermOpId e
    acExt.markTerm e

end Egrind.Grind.AC
