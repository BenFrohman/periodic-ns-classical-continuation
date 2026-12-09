/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-!
# Closed defeq-exception list for the Truth Gate

Benjamin Stanley Frohman, Dec 2, 2026, 3:35 AM CT (America/Chicago):
"Relax the gate rule for these 12 lemmas".

A paper transcription of one of these (and only these) declarations may be
definitionally equal to the corresponding `formal_claim`. Every other
`formal_claim` / `paper_claim` pair that is definitionally equal still fails
the Truth Gate.

This exception does not weaken any other check: each lemma must still be
built by the kernel, depend only on `propext`, `Classical.choice` and
`Quot.sound`, and be quoted verbatim in its lock; `paper_claim` must still
be an independent transcription (not an alias of `formal_claim`).

The same closed list is recorded in `scripts/defeq_allowed_lemmas.txt`.
CI (`scripts/truth_gate_check.py`) fails if either list contains any other
name, a duplicate, or more than these 12.
-/

namespace PeriodicNSContinuation.TruthGateDefeqAllowed

/-- Fully qualified names of the twelve lemmas covered by the author's
2026-12-02 defeq exception. Closed: no other name, no more than these 12. -/
def defeqAllowedLemmaStrings : List String :=
  [ "PeriodicNSContinuation.Corrected.eq_zero_of_deriv_le_mul"
  , "PeriodicNSContinuation.riccati_barrier_Ioo"
  , "PeriodicNSContinuation.cubic_riccati_barrier"
  , "PeriodicNSContinuation.exp_gronwall_Ioo"
  , "PeriodicNSContinuation.gronwall_integrating_factor"
  , "PeriodicNSContinuation.uniform_cubic_rate_false_of_scaling"
  , "PeriodicNSContinuation.inner_perpPart"
  , "PeriodicNSContinuation.abs_cfDepletion_le"
  , "PeriodicNSContinuation.cfDepletion_le_of_holder"
  , "PeriodicNSContinuation.tetherForm_zero"
  , "PeriodicNSContinuation.tetherGeometricControl_zero"
  , "PeriodicNSContinuation.hasDerivAt_vortDir_lagrangian" ]

end PeriodicNSContinuation.TruthGateDefeqAllowed
