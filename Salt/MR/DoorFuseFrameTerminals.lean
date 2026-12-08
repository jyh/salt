/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.DoorFuseFrameReach
import Salt.MR.M4ArithZero
import Salt.MR.M4ArithZeroLinear
import Salt.MR.M4CapWire
import Salt.MR.M4SocketDischarge
import Salt.MR.M4SocketFused
import Salt.MR.M4SocketLinear
import Salt.MR.RamErrWS
import Salt.MR.S11Hoist
import Salt.MR.S11HoistLinear

/-!
# ⟦THE FLOOR-CARRYING SOCKET TERMINALS⟧ — one kernel refutation per terminal, `M ≤ 2^{62482}`

The 56 socket terminals below (`m4_socket_discharged_*`, base · `_gk` · `_L` · `_L_gk`) each
carry the window hypothesis `hHreg` (the regime floor), `1 ≤ M`, a `Cp ≥ 0` (or `0 < Cp`) and a
frame antecedent `∀ H L q j A s, SocketBase(L) R M … → DoorFuseFrame{,_gk,_L,_L_gk} M (A + s) j
Ct Cp (ε (A + s))`.  `DoorFuseFrameReach` refutes that frame antecedent at every regime under the
floor for every `M ≤ 2^{62482}`.

`#terminal_vacuity t` makes that a theorem per terminal, `t_antecedents_false`.  It walks `t`'s
type through `∀`, `∃` and `∧` (a left conjunct becomes a hypothesis), up to the first frame
binder.  There it elaborates the matching `_hframe_false_of_hHreg` kill, finding `hHreg`, `1 ≤ M`
and `Cp ≥ 0` among the terminal's own binders by `assumption`.  `hMk` is cleared first: it is
the newest hypothesis, and matching a goal against `M ≤ 2^62482` can evaluate the power.  The
statement it adds reads `∀ <t's binders up to the frame>, M ≤ 2^62482 → False`, and the kernel
checks it.

The command refuses: an elaboration error is thrown (never turned into `sorry`), and a value
carrying `sorry` or a metavariable is refused.  Any miss fails this module's build.
`#terminal_vacuity_axioms` prints how many theorems it added and any that leave
`[propext, Classical.choice, Quot.sound]`.

NOT here: any `M` past `2^{62482}`; the binders after the frame (none is needed); and the live
S16 frame `DoorFuseFrame_pool'_L_gk`, which no terminal below carries.
-/

open Lean Meta Elab Term Command

namespace Salt.MR.TerminalVacuity

/-- The kill for a frame head constant. -/
def killFor (c : Name) : Option Name :=
  if c == ``Salt.MR.DoorFuseFrame then some ``Salt.MR.doorFuseFrame_hframe_false_of_hHreg
  else if c == ``Salt.MR.DoorFuseFrame_gk then some ``Salt.MR.doorFuseFrame_gk_hframe_false_of_hHreg
  else if c == ``Salt.MR.DoorFuseFrame_L then some ``Salt.MR.doorFuseFrame_L_hframe_false_of_hHreg
  else if c == ``Salt.MR.DoorFuseFrame_L_gk then
    some ``Salt.MR.doorFuseFrame_L_gk_hframe_false_of_hHreg
  else none

/-- A frame binder: at least seven binders and a conclusion headed by one of the four frames.
Returns the kill, and `f` when the last argument is `f (A + s)` with `f` free of the binders. -/
def frameKill? (t : Expr) : MetaM (Option (Name × Option Expr)) :=
  forallTelescope t fun ys body => do
    if ys.size < 7 then return none
    let some c := body.getAppFn.constName? | return none
    let some kill := killFor c | return none
    let args := body.getAppArgs
    if args.isEmpty then return some (kill, none)
    let last := args.back!
    if last.isApp then
      let f := last.appFn!
      if ys.any (fun y => f.containsFVar y.fvarId!) then return some (kill, none)
      return some (kill, some f)
    return some (kill, none)

/-- Elaborate the kill at the frame binder `hf`; errors are thrown, never turned into `sorry`. -/
def tryKill (kill : Name) (hf : Expr) (epsf? : Option Expr) : TermElabM Expr := do
  let hfS ← exprToSyntax hf
  let killId := mkIdent kill
  let stx ← match epsf? with
    | some ef => do
      let efS ← exprToSyntax ef
      `(fun hMk => $killId:ident (k := 62482) (epsf := $efS)
          (hHreg := by clear hMk; assumption) (hM := by clear hMk; assumption)
          (hMk := hMk) (hk := by norm_num)
          (hCp := by clear hMk; first | assumption | exact le_of_lt (by assumption))
          (hframe := $hfS))
    | none =>
      `(fun hMk => $killId:ident (k := 62482)
          (hHreg := by clear hMk; assumption) (hM := by clear hMk; assumption)
          (hMk := hMk) (hk := by norm_num)
          (hCp := by clear hMk; first | assumption | exact le_of_lt (by assumption))
          (hframe := $hfS))
  let v ← withoutErrToSorry do
    let v ← elabTerm stx none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars v
  if v.hasSorry then throwError "the elaborated kill contains `sorry`"
  if v.hasMVar then throwError "the elaborated kill has unassigned metavariables"
  return v

/-- Walk a terminal's type to its first frame binder; return the closed statement and proof. -/
partial def walk (e : Expr) (xs : Array Expr) (i : Nat) : TermElabM (Option (Expr × Expr)) := do
  let e ← instantiateMVars e
  match e with
  | .forallE _ t b bi =>
    withLocalDecl (Name.mkSimple s!"x{i}") bi t fun x => do
      let xs := xs.push x
      match ← frameKill? t with
      | some (kill, ef) =>
        let val ← tryKill kill x ef
        let ty ← inferType val
        return some (← mkForallFVars xs ty, ← mkLambdaFVars xs val)
      | none => walk (b.instantiate1 x) xs (i + 1)
  | _ =>
    if e.isAppOfArity ``Exists 2 then
      match e.appArg! with
      | .lam _ t b _ =>
        withLocalDecl (Name.mkSimple s!"x{i}") .default t fun x =>
          walk (b.instantiate1 x) (xs.push x) (i + 1)
      | _ => return none
    else if e.isAppOfArity ``And 2 then
      withLocalDecl (Name.mkSimple s!"x{i}") .default e.appFn!.appArg! fun h =>
        walk e.appArg! (xs.push h) (i + 1)
    else return none

/-- `#terminal_vacuity t₁ t₂ …` adds `tᵢ_antecedents_false` for each terminal, or fails. -/
elab "#terminal_vacuity " ids:ident* : command => do
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo c
    let r ← liftTermElabM <| walk ci.type #[] 0
    let some (ty, v) := r | throwError "{c}: no frame binder on the walk"
    let dn := c.appendAfter "_antecedents_false"
    liftCoreM <| addDecl (Declaration.thmDecl
      { name := dn, levelParams := ci.levelParams, type := ty, value := v })
  logInfo m!"terminal_vacuity: {ids.size} theorems added"

/-- Count this module's `_antecedents_false` theorems and name any outside the three axioms. -/
elab "#terminal_vacuity_axioms" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let mut n : Nat := 0
  for (c, _) in env.constants.map₂.toList do
    if c.toString.endsWith "_antecedents_false" then
      n := n + 1
      let axs ← liftCoreM <| Lean.collectAxioms c
      if axs.any (fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound) then
        bad := bad.push c
  let head := m!"terminal_vacuity_axioms: {n} theorems, {bad.size} outside"
  logInfo m!"{head} [propext, Classical.choice, Quot.sound]: {bad}"

end Salt.MR.TerminalVacuity

open Salt.MR

#terminal_vacuity
  m4_socket_discharged_conditional_zero
  m4_socket_discharged_bandfree_zero
  m4_socket_discharged_conditional_zero_gk
  m4_socket_discharged_bandfree_zero_gk
  m4_socket_discharged_conditional_zero_L
  m4_socket_discharged_bandfree_zero_L
  m4_socket_discharged_fused_L
  m4_socket_discharged_conditional_zero_L_gk_kwide
  m4_socket_discharged_conditional_zero_L_gk
  m4_socket_discharged_bandfree_zero_L_gk_kwide
  m4_socket_discharged_bandfree_zero_L_gk
  m4_socket_discharged_fused_L_gk_kwide
  m4_socket_discharged_fused_L_gk
  m4_socket_discharged_capwired
  m4_socket_discharged_capwired_perBlock
  m4_socket_discharged_capwired_gk
  m4_socket_discharged_capwired_perBlock_gk
  m4_socket_discharged_conditional
  m4_socket_discharged_bandfree
  m4_socket_discharged_conditional_gk
  m4_socket_discharged_bandfree_gk
  m4_socket_discharged_fused
  m4_socket_discharged_fused_gk
  m4_socket_discharged_conditional_L
  m4_socket_discharged_bandfree_L
  m4_socket_discharged_conditional_L_gk_kwide
  m4_socket_discharged_conditional_L_gk
  m4_socket_discharged_bandfree_L_gk_kwide
  m4_socket_discharged_bandfree_L_gk
  m4_socket_discharged_capwired_ws
  m4_socket_discharged_capwired_ws_perBlock
  m4_socket_discharged_capwired_ws_gk
  m4_socket_discharged_capwired_ws_perBlock_gk
  m4_socket_discharged_fused_hoisted
  m4_socket_discharged_capwired_ws_hoisted
  m4_socket_discharged_capwired_ws_hoisted_perBlock
  m4_socket_discharged_fused_split
  m4_socket_discharged_capwired_ws_hoisted_perBlock_split
  m4_socket_discharged_fused_split_graded
  m4_socket_discharged_capwired_ws_hoisted_perBlock_split_graded
  m4_socket_discharged_fused_hoisted_gk
  m4_socket_discharged_capwired_ws_hoisted_gk
  m4_socket_discharged_capwired_ws_hoisted_perBlock_gk
  m4_socket_discharged_fused_split_gk
  m4_socket_discharged_capwired_ws_hoisted_perBlock_split_gk
  m4_socket_discharged_fused_split_graded_gk
  m4_socket_discharged_capwired_ws_hoisted_perBlock_split_graded_gk
  m4_socket_discharged_fused_hoisted_L
  m4_socket_discharged_fused_split_L
  m4_socket_discharged_fused_split_graded_L
  m4_socket_discharged_fused_hoisted_L_gk_kwide
  m4_socket_discharged_fused_hoisted_L_gk
  m4_socket_discharged_fused_split_L_gk_kwide
  m4_socket_discharged_fused_split_L_gk
  m4_socket_discharged_fused_split_graded_L_gk_kwide
  m4_socket_discharged_fused_split_graded_L_gk

#terminal_vacuity_axioms
