/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import PeriodicNSContinuation.SemanticsPaper9
import PeriodicNSContinuation.EnergyEquality

/-!
# Truth Gate: additional lock "paper-statements-10" (see `TRUTH_GATE.md`)

PAPER_PATH: paper/periodic-ns-classical-continuation.tex
PAPER_SHA256: 3a53ec521f9a6d2e9ef2365a59d8d02f1865060f181539c6cc8779a6f231b913
PAPER_SECTION: Section "Further reductions of the open hypothesis (work in progress)", energy
equality and the standard smoothing form

Each claim `X` has `formal_claim_X` (the statement of the repository theorem),
`paper_claim_X` (an independent transcription of the quoted paper sentence, using only Mathlib,
the paper-side notions of the earlier locks, and the paper-side notions `pC` (C), `pS2std`
(S^{2,std}_ν) and `pI` (I_ν) defined below), and
`intended_correspondence_X : formal_claim_X ↔ paper_claim_X`.

The quoted sentences (verbatim from the paper):

PAPER_QUOTE_BEGIN
Precisely, write $\norm{v}_{L^2}=\norm{v}_{H^0}$ and let (C) be the statement: for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $v$, the family $2\operatorname{Re}\bigl(\overline{\hat v_{k,i}}\,F_0(\hat v)_{k,i}\bigr)$ is summable over $(k,i)$ and its sum is $0$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{energy_hasDerivAt} states: if (C) holds, then for every $\nu>0$, every field $u_0$, every real $T'$, every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$, and every $t\in(0,T')$, the function $s\mapsto\norm{u(s)}_{L^2}^2$ has derivative $-8\pi^2\nu\bigl(\norm{u(t)}_{H^1}^2-\norm{u(t)}_{L^2}^2\bigr)$ at $t$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
With (E$_\nu$) as above, \lean{periodicEnstrophyTimeIntegrable_of_cancellation} states: if (C) holds, then for every real $\nu$, (E$_\nu$) holds when $\nu>0$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
Precisely, for real $\nu$ let (S$^{2,\mathrm{std}}_\nu$) be the statement: there are reals $K$ and $m$ such that every smooth, divergence-free, $\mathbb{Z}^3$-periodic $v$ has $\sum_{k,i}(1+\abs{k}^2)^2\,2\operatorname{Re}\bigl(\overline{\hat v_{k,i}}\,F_\nu(\hat v)_{k,i}\bigr)\le K(1+\norm{v}_{H^1}^2)^m\bigl(\norm{v}_{H^2}\norm{v}_{H^2}^2\bigr)$; and for $\nu>0$ let (I$_\nu$) be the statement: for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$, every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, and every real $T$ with $\Tstar(u_0)=T$ for which some real $M$ has $\norm{u(t)}_{H^1}^2\le M$ for all $t\in[0,T)$, there is a function $G\colon\mathbb{R}\to\mathbb{R}$, continuous on $[0,T]$, with derivative $\norm{u(t)}_{H^2}$ at every $t\in(0,T)$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{periodicH1BlowupCriterion_of_smoothingStd} states: for every real $\nu$, if (S$^{2,\mathrm{std}}_\nu$) and (S$^3_\nu$) hold and (I$_\nu$) holds when $\nu>0$, then (L$_\nu$) holds when $\nu>0$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{periodicBKMIntegrability_of_classical_bending_std} states: for every real $\nu$, if (C), (S$^{2,\mathrm{std}}_\nu$) and (S$^3_\nu$) hold and (H$_\nu$), (I$_\nu$), (A$_\nu$) and (B$_\nu$) hold when $\nu>0$, then the hypothesis \lean{PeriodicBKMIntegrability}~$\nu$ holds in the form stated in Section~\ref{sec:conditional}.
PAPER_QUOTE_END

Scope: this lock covers the claims listed in `TRUTH_GATE.lock` (`additional_locks`). It is not yet the
whole paper; the statements still outside every lock are listed there. (S^{2,std}_ν), (I_ν), (S³_ν),
(H_ν), (A_ν), (B_ν) are open hypotheses; (C) is proved separately (lock paper-statements-3) but is a
hypothesis of these theorems. Nothing here proves Statement (B), global regularity, or any Clay
problem.
-/

namespace TruthGatePaper10

open FeffermanClayNS NavierStokes3D PeriodicNSContinuation TorusFourierNS TruthGate TruthGatePaper
  TruthGatePaper2 TruthGatePaper3 TruthGatePaper5 TruthGatePaper8 TruthGatePaper9 MeasureTheory

-- TRUTH-GATE LOCK BEGIN
/-! ### Paper-side notions (Mathlib only, plus the earlier locks' paper-side notions) -/

/-- Paper: (C), the Fourier form of `⟨(u·∇)u, u⟩ = 0`. -/
def pC : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum v →
    Summable (fun q : (Fin 3 → ℤ) × Fin 3 =>
      2 * ((starRingEnd ℂ) (pFC v q.1 q.2) * pNS 0 (pFC v) q.1 q.2).re) ∧
    ∑' q : (Fin 3 → ℤ) × Fin 3, 2 * ((starRingEnd ℂ) (pFC v q.1 q.2) * pNS 0 (pFC v) q.1 q.2).re = 0

/-- Paper: (S^{2,std}_ν). -/
def pS2std (ν : ℝ) : Prop :=
  ∃ K m : ℝ, ∀ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum v →
    ∑' q : (Fin 3 → ℤ) × Fin 3, (1 + ∑ j : Fin 3, ((q.1 j : ℝ)) ^ 2) ^ (2 : ℝ) *
        (2 * ((starRingEnd ℂ) (pFC v q.1 q.2) * pNS ν (pFC v) q.1 q.2).re) ≤
      K * (1 + pHsNorm 1 v ^ 2) ^ m * (pHsNorm 2 v * pHsNorm 2 v ^ 2)

/-- Paper: (I_ν). -/
def pI (ν : ℝ) : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
    ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
      ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) →
        (∃ M : ℝ, ∀ t ∈ Set.Ico (0:ℝ) T, pHsNorm 1 (u t) ^ 2 ≤ M) →
        ∃ G : ℝ → ℝ, ContinuousOn G (Set.Icc 0 T) ∧
          ∀ t ∈ Set.Ioo (0:ℝ) T, HasDerivAt G (pHsNorm 2 (u t)) t

/-! ### The claims -/

/-- `energy_hasDerivAt`. -/
def formal_claim_energyDeriv : Prop :=
  PeriodicNonlinearEnergyCancellation → ∀ ν : ℝ, 0 < ν →
    ∀ (u₀ : VelocityField) (u : TimeDependentVelocity) (p : TimeDependentPressure) (T' : ℝ),
      IsPeriodicSmoothSolutionOn ν u₀ (fun _ _ => 0) T' u p → ∀ t ∈ Set.Ioo (0:ℝ) T',
        HasDerivAt (fun t => hsSq 0 (u t)) (-(8 * Real.pi ^ 2 * ν) * (h1Sq (u t) - hsSq 0 (u t))) t
/-- Paper: under (C), the energy equality on a solution interval. -/
def paper_claim_energyDeriv : Prop :=
  pC → ∀ ν : ℝ, 0 < ν →
    ∀ (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (T' : ℝ)
      (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), paperSolOn ν u₀ T' u p →
      ∀ t ∈ Set.Ioo (0:ℝ) T',
        HasDerivAt (fun s => pHsNorm 0 (u s) ^ 2)
          (-(8 * Real.pi ^ 2 * ν) * (pHsNorm 1 (u t) ^ 2 - pHsNorm 0 (u t) ^ 2)) t

/-- `periodicEnstrophyTimeIntegrable_of_cancellation`. -/
def formal_claim_enstIntOfCancel : Prop :=
  PeriodicNonlinearEnergyCancellation → ∀ ν : ℝ, PeriodicEnstrophyTimeIntegrable ν
/-- Paper: (C) gives (E_ν). -/
def paper_claim_enstIntOfCancel : Prop := pC → ∀ ν : ℝ, 0 < ν → pE ν

/-- `periodicH1BlowupCriterion_of_smoothingStd`. -/
def formal_claim_h1OfSmoothingStd : Prop :=
  ∀ ν : ℝ, PeriodicH2SmoothingRateStd ν → PeriodicH2RootTimeIntegrable ν →
    PeriodicH3SmoothingRate ν → PeriodicH1BlowupCriterion ν
/-- Paper: (S^{2,std}_ν), (S³_ν) and (I_ν) give (L_ν). -/
def paper_claim_h1OfSmoothingStd : Prop :=
  ∀ ν : ℝ, pS2std ν → pS3 ν → (0 < ν → pI ν) → (0 < ν → pH1Blowup ν)

/-- `periodicBKMIntegrability_of_classical_bending_std`. -/
def formal_claim_bkmOfClassicalBendingStd : Prop :=
  ∀ ν : ℝ, PeriodicHolderStretchingEstimate ν → PeriodicNonlinearEnergyCancellation →
    PeriodicH2SmoothingRateStd ν → PeriodicH2RootTimeIntegrable ν → PeriodicH3SmoothingRate ν →
    PeriodicBendingRateHiddenProperty ν → PeriodicBKMIntegrability ν
/-- Paper: (C), (S^{2,std}_ν), (S³_ν), (H_ν), (I_ν), (A_ν), (B_ν) give the hypothesis. -/
def paper_claim_bkmOfClassicalBendingStd : Prop :=
  ∀ ν : ℝ, pC → pS2std ν → pS3 ν → (0 < ν → pH ν) → (0 < ν → pI ν) → (0 < ν → pA ν) →
    (0 < ν → pB ν) → paperBKMInt ν

/-! ### Bridges -/

theorem cancel_iff : PeriodicNonlinearEnergyCancellation ↔ pC :=
  TruthGatePaper3.intended_correspondence_energyCancel

theorem sqrt_eq (v : VelocityField) : Real.sqrt (hsSq 2 v) = pHsNorm 2 v := by
  rw [hsSq_eq]
  rfl

theorem sqrt_hsNorm_sq (s : ℝ) (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    Real.sqrt (pHsNorm s v ^ 2) = pHsNorm s v :=
  Real.sqrt_sq (by unfold pHsNorm; exact Real.sqrt_nonneg _)

theorem s2std_iff (ν : ℝ) : PeriodicH2SmoothingRateStd ν ↔ pS2std ν := by
  unfold PeriodicH2SmoothingRateStd pS2std
  simp only [ns_eq, fc_eq, rateOf_eq, pRate, pW, hsSq_norm, h1Sq_eq, sqrt_hsNorm_sq]
  constructor
  · rintro ⟨K, m, h⟩
    exact ⟨K, m, fun v hv => h v ((data_iff' v).2 hv)⟩
  · rintro ⟨K, m, h⟩
    exact ⟨K, m, fun v hv => h v ((data_iff' v).1 hv)⟩

theorem i_iff (ν : ℝ) : PeriodicH2RootTimeIntegrable ν ↔ (0 < ν → pI ν) := by
  refine gen_iff (fun _ u T => ?_) ν
  simp only [h1Sq_eq, sqrt_eq]

/-! ### Correspondences -/

theorem intended_correspondence_energyDeriv :
    formal_claim_energyDeriv ↔ paper_claim_energyDeriv := by
  constructor
  · intro h hC ν hν u₀ T' u p hs t ht
    have h1 := h (cancel_iff.2 hC) ν hν u₀ u p T' ((TruthGate.solOn_iff ν u₀ T' u p).2 hs) t ht
    simp only [hsSq_norm, h1Sq_eq] at h1
    exact h1
  · intro h hC ν hν u₀ u p T' hs t ht
    have h1 := h (cancel_iff.1 hC) ν hν u₀ T' u p ((TruthGate.solOn_iff ν u₀ T' u p).1 hs) t ht
    simp only [hsSq_norm, h1Sq_eq]
    exact h1

theorem intended_correspondence_enstIntOfCancel :
    formal_claim_enstIntOfCancel ↔ paper_claim_enstIntOfCancel := by
  constructor
  · intro h hC ν hν
    exact (e_iff ν).1 (h (cancel_iff.2 hC) ν) hν
  · intro h hC ν
    exact (e_iff ν).2 (h (cancel_iff.1 hC) ν)

theorem intended_correspondence_h1OfSmoothingStd :
    formal_claim_h1OfSmoothingStd ↔ paper_claim_h1OfSmoothingStd := by
  constructor
  · intro h ν h2 h3 hI
    exact (TruthGatePaper7.blowup_iff' ν).1
      (h ν ((s2std_iff ν).2 h2) ((i_iff ν).2 hI) ((s3_iff ν).2 h3))
  · intro h ν h2 hI h3
    exact (TruthGatePaper7.blowup_iff' ν).2
      (h ν ((s2std_iff ν).1 h2) ((s3_iff ν).1 h3) ((i_iff ν).1 hI))

theorem intended_correspondence_bkmOfClassicalBendingStd :
    formal_claim_bkmOfClassicalBendingStd ↔ paper_claim_bkmOfClassicalBendingStd := by
  constructor
  · intro h ν hC h2 h3 hH hI hA hB
    exact (TruthGate.bkmInt_iff ν).1 (h ν ((h_iff ν).2 hH) (cancel_iff.2 hC) ((s2std_iff ν).2 h2)
      ((i_iff ν).2 hI) ((s3_iff ν).2 h3) ((bend_iff ν).2 ⟨hA, hB⟩))
  · intro h ν hH hC h2 hI h3 hb
    obtain ⟨hA, hB⟩ := (bend_iff ν).1 hb
    exact (TruthGate.bkmInt_iff ν).2 (h ν (cancel_iff.1 hC) ((s2std_iff ν).1 h2) ((s3_iff ν).1 h3)
      ((h_iff ν).1 hH) ((i_iff ν).1 hI) hA hB)
-- TRUTH-GATE LOCK END

theorem formal_claim_holds_energyDeriv : formal_claim_energyDeriv :=
  fun hC _ hν _ _ _ _ hsol _ ht => energy_hasDerivAt hC hν hsol ht
theorem paper_claim_holds_energyDeriv : paper_claim_energyDeriv :=
  intended_correspondence_energyDeriv.mp formal_claim_holds_energyDeriv

theorem formal_claim_holds_enstIntOfCancel : formal_claim_enstIntOfCancel :=
  fun hC ν => periodicEnstrophyTimeIntegrable_of_cancellation hC ν
theorem paper_claim_holds_enstIntOfCancel : paper_claim_enstIntOfCancel :=
  intended_correspondence_enstIntOfCancel.mp formal_claim_holds_enstIntOfCancel

theorem formal_claim_holds_h1OfSmoothingStd : formal_claim_h1OfSmoothingStd :=
  fun _ h2 hI h3 => periodicH1BlowupCriterion_of_smoothingStd h2 hI h3
theorem paper_claim_holds_h1OfSmoothingStd : paper_claim_h1OfSmoothingStd :=
  intended_correspondence_h1OfSmoothingStd.mp formal_claim_holds_h1OfSmoothingStd

theorem formal_claim_holds_bkmOfClassicalBendingStd : formal_claim_bkmOfClassicalBendingStd :=
  fun _ hS hC h2 hI h3 hB => periodicBKMIntegrability_of_classical_bending_std hS hC h2 hI h3 hB
theorem paper_claim_holds_bkmOfClassicalBendingStd : paper_claim_bkmOfClassicalBendingStd :=
  intended_correspondence_bkmOfClassicalBendingStd.mp formal_claim_holds_bkmOfClassicalBendingStd

end TruthGatePaper10
