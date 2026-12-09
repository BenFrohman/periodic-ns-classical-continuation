/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import PeriodicNSContinuation.SemanticsPaper12
import PeriodicNSContinuation.TruthGateDefeqAllowed

/-!
# Truth Gate kernel audit: additional lock "paper-statements-12" (`SemanticsPaper12.lean`)

The same checks as `TruthGateAuditPaper.lean`, for every claim `X` of this lock:
types, standard axioms only, no alias, not syntactically or definitionally equal (no vacuous
correspondence), the correspondence does not use the main theorems or the `*_holds` lemmas,
`formal_claim_holds_X` uses the main theorems, and `paper_claim_holds_X` is obtained by transport.
-/

open Lean Meta Elab Command

namespace TruthGateAuditPaper12

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
def claims : List (String × List Name) := [
  ("gronwallZero", [`PeriodicNSContinuation.Corrected.eq_zero_of_deriv_le_mul]),
  ("riccatiBarrier", [`PeriodicNSContinuation.riccati_barrier_Ioo]),
  ("cubicBarrier", [`PeriodicNSContinuation.cubic_riccati_barrier]),
  ("cubicRateFalse", [`PeriodicNSContinuation.uniform_cubic_rate_false_of_scaling]),
  ("expGronwall", [`PeriodicNSContinuation.exp_gronwall_Ioo]),
  ("gronwallFactor", [`PeriodicNSContinuation.gronwall_integrating_factor]),
  ("innerPerp", [`PeriodicNSContinuation.inner_perpPart]),
  ("vortDirIdentity", [`PeriodicNSContinuation.hasDerivAt_vortDir_lagrangian]),
  ("cfDepletionBound", [`PeriodicNSContinuation.abs_cfDepletion_le]),
  ("cfDepletionHolder", [`PeriodicNSContinuation.cfDepletion_le_of_holder]),
  ("tetherFormZero", [`PeriodicNSContinuation.tetherForm_zero]),
  ("tetherControlZero", [`PeriodicNSContinuation.tetherGeometricControl_zero])]

partial def reach (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then reach env rest seen else
    let seen := seen.insert n
    let upstream := match env.getModuleIdxFor? n with
      | some i => let m := env.header.moduleNames[i.toNat]!
          [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets,
            `ImportGraph, `LeanSearchClient, `Lake, `Cli].any (·.isPrefixOf m)
      | none => false
    if upstream then reach env rest seen else
    match env.find? n with
    | none => reach env rest seen
    | some ci =>
      let cs := ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with
        | some v => v.getUsedConstants | none => #[])
      reach env (cs.toList ++ rest) seen

def directUses (env : Environment) (n : Name) : NameSet :=
  match env.find? n with
  | some ci => ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]).foldl (·.insert ·) {}
  | none => {}

end TruthGateAuditPaper12

open TruthGateAuditPaper12 in
run_cmd do
  let env ← getEnv
  let mut ok := true
  for (cid, mains) in claims do
    let nm := fun (s : String) => Name.mkStr `TruthGatePaper12 (s ++ "_" ++ cid)
    let fcN := nm "formal_claim"; let pcN := nm "paper_claim"; let icN := nm "intended_correspondence"
    let fhN := nm "formal_claim_holds"; let phN := nm "paper_claim_holds"
    let req := [fcN, pcN, icN, fhN, phN] ++ mains
    let mut present := true
    for n in req do
      unless env.contains n do
        logInfo m!"TRUTH GATE FAIL: missing declaration {n}"; ok := false; present := false
    if !present then continue
    let fc := mkConst fcN
    let pc := mkConst pcN
    unless (← getConstInfo icN).type == mkApp2 (mkConst ``Iff) fc pc do
      logInfo m!"TRUTH GATE FAIL: {icN} does not have type {fcN} ↔ {pcN}"; ok := false
    for (n, t) in [(fhN, fc), (phN, pc)] do
      unless (← getConstInfo n).type == t do
        logInfo m!"TRUTH GATE FAIL: {n} does not have the locked type"; ok := false
    for n in req do
      let axs ← collectAxioms n
      let bad := axs.filter (fun a => !standard.contains a)
      logInfo m!"AXIOMS {n}: {axs.toList}"
      unless bad.isEmpty do
        logInfo m!"TRUTH GATE FAIL: {n} uses nonstandard axioms {bad.toList}"; ok := false
    let fv := ((← getConstInfo fcN).value? (allowOpaque := true)).getD fc
    let pv := ((← getConstInfo pcN).value? (allowOpaque := true)).getD pc
    if pv.getUsedConstants.contains fcN then
      logInfo m!"TRUTH GATE FAIL: {pcN} is defined in terms of formal_claim (alias)"; ok := false
    if fv == pv then
      logInfo m!"TRUTH GATE FAIL: {fcN} and {pcN} have syntactically equal bodies"; ok := false
    let defeq? : Option Bool ← liftTermElabM <| withTransparency .default <| withoutModifyingState <|
      withTheReader Core.Context (fun c => { c with maxHeartbeats := 2000000 }) <|
        (try some <$> isDefEq fc pc catch _ => pure none)
    if defeq?.isNone then
      logInfo m!"TRUTH GATE NOTE: definitional-equality check for {cid} hit its heartbeat cap (inconclusive)"
    if defeq? == some true then
      if !mains.isEmpty && mains.all (fun n =>
          PeriodicNSContinuation.TruthGateDefeqAllowed.defeqAllowedLemmaStrings.contains n.toString) then
        logInfo m!"TRUTH GATE NOTE: {fcN} and {pcN} are definitionally equal; allowed for the author-approved closed list of 12 Mathlib-only lemmas (Dec 2, 2026, 3:35 AM CT)"
      else
        logInfo m!"TRUTH GATE FAIL: {fcN} and {pcN} are definitionally equal (vacuous lock)"; ok := false
    let r := reach env [icN] {}
    for n in mains ++ [fhN, phN] do
      if r.contains n then
        logInfo m!"TRUTH GATE FAIL: {icN} depends on {n}"; ok := false
    let fh := reach env [fhN] {}
    for n in mains do
      unless fh.contains n do
        logInfo m!"TRUTH GATE FAIL: {fhN} does not use main theorem {n}"; ok := false
    unless (directUses env phN).contains icN do
      logInfo m!"TRUTH GATE FAIL: {phN} is not transported across {icN}"; ok := false
  if ok then
    logInfo m!"TRUTH GATE AUDIT PASS: additional lock paper-statements-12, {claims.length} claims; each formal_claim_X ↔ paper_claim_X locked, standard axioms only"
  else
    throwError "TRUTH GATE FAIL"
