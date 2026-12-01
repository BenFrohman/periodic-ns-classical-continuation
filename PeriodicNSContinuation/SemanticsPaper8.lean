/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import PeriodicNSContinuation.SemanticsPaper5
import PeriodicNSContinuation.ClassicalSteps

/-!
# Truth Gate: additional lock "paper-statements-8" (see `TRUTH_GATE.md`)

PAPER_PATH: paper/periodic-ns-classical-continuation.tex
PAPER_SHA256: 3a53ec521f9a6d2e9ef2365a59d8d02f1865060f181539c6cc8779a6f231b913
PAPER_SECTION: Section "Further reductions of the open hypothesis (work in progress)", Leray and
analytic CF breakdown

Each claim `X` has `formal_claim_X` (the statement of the repository theorem),
`paper_claim_X` (an independent transcription of the quoted paper sentence, using only Mathlib,
the paper-side notions of the earlier locks, and the paper-side notions `pS2` (S²_ν) and `pS3`
(S³_ν) defined below), and `intended_correspondence_X : formal_claim_X ↔ paper_claim_X`.

The quoted sentences (verbatim from the paper):

PAPER_QUOTE_BEGIN
Precisely, \lean{hsSq_bounded_of_rate} states: for every $\nu>0$, all reals $s$ and $A$, every field $u_0$, every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, and every real $T$ with $\Tstar(u_0)=T$, if $\sum_{k,i}(1+\abs{k}^2)^s\,2\operatorname{Re}\bigl(\overline{\widehat{u(t)}_{k,i}}\,F_\nu(\widehat{u(t)})_{k,i}\bigr)\le A\norm{u(t)}_{H^s}^2$ for all $t\in(0,T)$, then some real $M$ has $\norm{u(t)}_{H^s}^2\le M$ for all $t\in[0,T)$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
For real $\nu$ let (S$^2_\nu$) be the statement: there are reals $K$ and $m$ such that every smooth, divergence-free, $\mathbb{Z}^3$-periodic $v$ has $\sum_{k,i}(1+\abs{k}^2)^2\,2\operatorname{Re}\bigl(\overline{\hat v_{k,i}}\,F_\nu(\hat v)_{k,i}\bigr)\le K(1+\norm{v}_{H^1}^2)^m\norm{v}_{H^2}^2$; and let (S$^3_\nu$) be the statement: there are reals $K$ and $m$ such that every smooth, divergence-free, $\mathbb{Z}^3$-periodic $v$ has $\sum_{k,i}(1+\abs{k}^2)^3\,2\operatorname{Re}\bigl(\overline{\hat v_{k,i}}\,F_\nu(\hat v)_{k,i}\bigr)\le K(1+\norm{v}_{H^2}^2)^m\norm{v}_{H^3}^2$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
With (L$_\nu$) as above, \lean{periodicH1BlowupCriterion_of_smoothing} states: for every real $\nu$, if (S$^2_\nu$) and (S$^3_\nu$) hold, then (L$_\nu$) holds when $\nu>0$.
PAPER_QUOTE_END

Scope: this lock covers the claims listed in `TRUTH_GATE.lock` (`additional_locks`). It is not yet the
whole paper; the statements still outside every lock are listed there. (S²_ν) and (S³_ν) are open
hypotheses, not results (the paper records that (S²_ν) is stronger than the standard estimate).
Nothing here proves Statement (B), global regularity, or any Clay problem.
-/

namespace TruthGatePaper8

open FeffermanClayNS NavierStokes3D PeriodicNSContinuation TorusFourierNS TruthGate TruthGatePaper
  TruthGatePaper2 TruthGatePaper3 TruthGatePaper5 MeasureTheory

-- TRUTH-GATE LOCK BEGIN
/-! ### Paper-side notions (Mathlib only, plus the earlier locks' paper-side notions) -/

/-- Paper: (S²_ν). -/
def pS2 (ν : ℝ) : Prop :=
  ∃ K m : ℝ, ∀ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum v →
    ∑' q : (Fin 3 → ℤ) × Fin 3, (1 + ∑ j : Fin 3, ((q.1 j : ℝ)) ^ 2) ^ (2 : ℝ) *
        (2 * ((starRingEnd ℂ) (pFC v q.1 q.2) * pNS ν (pFC v) q.1 q.2).re) ≤
      K * (1 + pHsNorm 1 v ^ 2) ^ m * pHsNorm 2 v ^ 2

/-- Paper: (S³_ν). -/
def pS3 (ν : ℝ) : Prop :=
  ∃ K m : ℝ, ∀ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum v →
    ∑' q : (Fin 3 → ℤ) × Fin 3, (1 + ∑ j : Fin 3, ((q.1 j : ℝ)) ^ 2) ^ (3 : ℝ) *
        (2 * ((starRingEnd ℂ) (pFC v q.1 q.2) * pNS ν (pFC v) q.1 q.2).re) ≤
      K * (1 + pHsNorm 2 v ^ 2) ^ m * pHsNorm 3 v ^ 2

/-! ### The claims -/

/-- `hsSq_bounded_of_rate`. -/
def formal_claim_hsBounded : Prop :=
  ∀ ν s A : ℝ, 0 < ν → ∀ (u₀ : VelocityField) (u : TimeDependentVelocity)
    (p : TimeDependentPressure), IsPeriodicMaximalSolution ν u₀ u p →
    ∀ T : ℝ, periodicTstar ν u₀ = (T : EReal) →
      (∀ t ∈ Set.Ioo (0:ℝ) T,
        rateOf s (fourierNSField ν (fourierCoeffVF (u t))) (fourierCoeffVF (u t)) ≤
          A * hsSq s (u t)) →
      ∃ M : ℝ, ∀ t ∈ Set.Ico (0:ℝ) T, hsSq s (u t) ≤ M
/-- Paper: a linear `H^s` rate bound on `(0, T)` bounds `‖u‖²_{H^s}` on `[0, T)`. -/
def paper_claim_hsBounded : Prop :=
  ∀ ν s A : ℝ, 0 < ν → ∀ (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
    ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) →
      (∀ t ∈ Set.Ioo (0:ℝ) T,
        ∑' q : (Fin 3 → ℤ) × Fin 3, (1 + ∑ j : Fin 3, ((q.1 j : ℝ)) ^ 2) ^ s *
            (2 * ((starRingEnd ℂ) (pFC (u t) q.1 q.2) * pNS ν (pFC (u t)) q.1 q.2).re) ≤
          A * pHsNorm s (u t) ^ 2) →
      ∃ M : ℝ, ∀ t ∈ Set.Ico (0:ℝ) T, pHsNorm s (u t) ^ 2 ≤ M

/-- `periodicH1BlowupCriterion_of_smoothing`. -/
def formal_claim_h1OfSmoothing : Prop :=
  ∀ ν : ℝ, PeriodicH2SmoothingRate ν → PeriodicH3SmoothingRate ν → PeriodicH1BlowupCriterion ν
/-- Paper: (S²_ν) and (S³_ν) give (L_ν). -/
def paper_claim_h1OfSmoothing : Prop :=
  ∀ ν : ℝ, pS2 ν → pS3 ν → (0 < ν → pH1Blowup ν)

/-! ### Bridges -/

theorem hsSq_norm (s : ℝ) (v : VelocityField) : hsSq s v = pHsNorm s v ^ 2 := by
  rw [hsNorm_sq]
  exact hsSq_eq s v

theorem s2_iff (ν : ℝ) : PeriodicH2SmoothingRate ν ↔ pS2 ν := by
  unfold PeriodicH2SmoothingRate pS2
  simp only [ns_eq, fc_eq, rateOf_eq, pRate, pW, hsSq_norm, h1Sq_eq]
  constructor
  · rintro ⟨K, m, h⟩
    exact ⟨K, m, fun v hv => h v ((data_iff' v).2 hv)⟩
  · rintro ⟨K, m, h⟩
    exact ⟨K, m, fun v hv => h v ((data_iff' v).1 hv)⟩

theorem s3_iff (ν : ℝ) : PeriodicH3SmoothingRate ν ↔ pS3 ν := by
  unfold PeriodicH3SmoothingRate pS3
  simp only [ns_eq, fc_eq, rateOf_eq, pRate, pW, hsSq_norm]
  constructor
  · rintro ⟨K, m, h⟩
    exact ⟨K, m, fun v hv => h v ((data_iff' v).2 hv)⟩
  · rintro ⟨K, m, h⟩
    exact ⟨K, m, fun v hv => h v ((data_iff' v).1 hv)⟩

/-! ### Correspondences -/

theorem intended_correspondence_hsBounded :
    formal_claim_hsBounded ↔ paper_claim_hsBounded := by
  constructor
  · intro h ν s A hν u₀ u p hm T hT hA
    have h1 := h ν s A hν u₀ u p ((maximal_iff ν u₀ u p).2 hm) T
      (by rw [TruthGate.tstar_eq]; exact hT)
      (fun t ht => by
        have := hA t ht
        simp only [ns_eq, fc_eq, rateOf_eq, pRate, pW, hsSq_norm]
        exact this)
    simpa only [hsSq_norm] using h1
  · intro h ν s A hν u₀ u p hm T hT hA
    have h1 := h ν s A hν u₀ u p ((maximal_iff ν u₀ u p).1 hm) T
      (by rw [← TruthGate.tstar_eq]; exact hT)
      (fun t ht => by
        have := hA t ht
        simp only [ns_eq, fc_eq, rateOf_eq, pRate, pW, hsSq_norm] at this
        exact this)
    simpa only [hsSq_norm] using h1

theorem intended_correspondence_h1OfSmoothing :
    formal_claim_h1OfSmoothing ↔ paper_claim_h1OfSmoothing := by
  constructor
  · intro h ν h2 h3 hν
    exact (blowup_iff ν hν).1 (h ν ((s2_iff ν).2 h2) ((s3_iff ν).2 h3))
  · intro h ν h2 h3 hν
    exact (blowup_iff ν hν).2 (h ν ((s2_iff ν).1 h2) ((s3_iff ν).1 h3) hν) hν
-- TRUTH-GATE LOCK END

theorem formal_claim_holds_hsBounded : formal_claim_hsBounded :=
  fun _ _ _ hν _ _ _ hm _ hT hA => hsSq_bounded_of_rate hν hm hT hA
theorem paper_claim_holds_hsBounded : paper_claim_hsBounded :=
  intended_correspondence_hsBounded.mp formal_claim_holds_hsBounded

theorem formal_claim_holds_h1OfSmoothing : formal_claim_h1OfSmoothing :=
  fun _ h2 h3 => periodicH1BlowupCriterion_of_smoothing h2 h3
theorem paper_claim_holds_h1OfSmoothing : paper_claim_h1OfSmoothing :=
  intended_correspondence_h1OfSmoothing.mp formal_claim_holds_h1OfSmoothing

end TruthGatePaper8
