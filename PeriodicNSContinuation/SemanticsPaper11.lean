/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import PeriodicNSContinuation.SemanticsPaper10
import PeriodicNSContinuation.BendingRate

/-!
# Truth Gate: additional lock "paper-statements-11" (see `TRUTH_GATE.md`)

PAPER_PATH: paper/periodic-ns-classical-continuation.tex
PAPER_SHA256: 2fb2e6869d1906e2f465ec205687c4d722ed9110344edfae9571c756226acb1b
PAPER_SECTION: Abstract and Section "Status", the bending route to the open hypothesis

Each claim `X` has `formal_claim_X` (the statement of the repository theorem),
`paper_claim_X` (an independent transcription of the quoted paper sentence, using only Mathlib
and the paper-side notions of the earlier locks), and
`intended_correspondence_X : formal_claim_X ↔ paper_claim_X`.

The quoted sentences (verbatim from the paper):

PAPER_QUOTE_BEGIN
Precisely, with (G$^1_\nu$), (L$_\nu$), (A$_\nu$) and (B$_\nu$) as in Section~\ref{sec:wip}, \lean{periodicBKMIntegrability_of_bending} states: for every real $\nu$, if (G$^1_\nu$), (L$_\nu$), (A$_\nu$) and (B$_\nu$) hold when $\nu>0$, then the hypothesis \lean{PeriodicBKMIntegrability}~$\nu$ holds in the form stated in Section~\ref{sec:conditional}.
PAPER_QUOTE_END

Scope: this lock covers the claims listed in `TRUTH_GATE.lock` (`additional_locks`). It is not yet the
whole paper; the statements still outside every lock are listed there. (G¹_ν), (L_ν), (A_ν), (B_ν)
are open hypotheses. Nothing here proves Statement (B), global regularity, or any Clay problem.
-/

namespace TruthGatePaper11

open FeffermanClayNS NavierStokes3D PeriodicNSContinuation TorusFourierNS TruthGate TruthGatePaper
  TruthGatePaper2 TruthGatePaper5 TruthGatePaper7 TruthGatePaper9 MeasureTheory

-- TRUTH-GATE LOCK BEGIN
/-! ### The claim -/

/-- `periodicBKMIntegrability_of_bending`. -/
def formal_claim_bkmOfBending : Prop :=
  ∀ ν : ℝ, PeriodicDirectionEnstrophyGrowthL1 ν → PeriodicH1BlowupCriterion ν →
    PeriodicBendingRateHiddenProperty ν → PeriodicBKMIntegrability ν
/-- Paper: (G¹_ν), (L_ν), (A_ν) and (B_ν) give the hypothesis. -/
def paper_claim_bkmOfBending : Prop :=
  ∀ ν : ℝ, (0 < ν → pG1 ν) → (0 < ν → pH1Blowup ν) → (0 < ν → pA ν) → (0 < ν → pB ν) →
    paperBKMInt ν

/-! ### Correspondence -/

theorem intended_correspondence_bkmOfBending :
    formal_claim_bkmOfBending ↔ paper_claim_bkmOfBending := by
  constructor
  · intro h ν hG hL hA hB
    exact (TruthGate.bkmInt_iff ν).1 (h ν ((g1_iff ν).2 hG) ((blowup_iff' ν).2 hL)
      ((bend_iff ν).2 ⟨hA, hB⟩))
  · intro h ν hG hL hb
    obtain ⟨hA, hB⟩ := (bend_iff ν).1 hb
    exact (TruthGate.bkmInt_iff ν).2 (h ν ((g1_iff ν).1 hG) ((blowup_iff' ν).1 hL) hA hB)
-- TRUTH-GATE LOCK END

theorem formal_claim_holds_bkmOfBending : formal_claim_bkmOfBending :=
  fun _ hG hL hB => periodicBKMIntegrability_of_bending hG hL hB
theorem paper_claim_holds_bkmOfBending : paper_claim_bkmOfBending :=
  intended_correspondence_bkmOfBending.mp formal_claim_holds_bkmOfBending

end TruthGatePaper11
