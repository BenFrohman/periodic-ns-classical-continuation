/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import PeriodicNSContinuation.SemanticsPaper3
import PeriodicNSContinuation.SmallDataAttack

/-!
# Truth Gate: additional lock "paper-statements-5" (see `TRUTH_GATE.md`)

PAPER_PATH: paper/periodic-ns-classical-continuation.tex
PAPER_SHA256: 784dddb5c49f0d0198222830af7abcf341b63500bb317050b29695907c05505d
PAPER_SECTION: Section "Further reductions of the open hypothesis (work in progress)", small `H¹` data

Each claim `X` has `formal_claim_X` (the statement of the repository theorem),
`paper_claim_X` (an independent transcription of the quoted paper sentence, using only Mathlib,
the paper-side notions of the earlier locks, and the paper-side notions `pH1Blowup` (the paper's
(L_ν)), `pRateBound` and `pRiccati` defined below), and
`intended_correspondence_X : formal_claim_X ↔ paper_claim_X`.

The quoted sentences (verbatim from the paper):

PAPER_QUOTE_BEGIN
Precisely, with (L$_\nu$) as below, \lean{periodicTstar_eq_top_of_smallH1} states: for every $\nu>0$ and all reals $\alpha$ and $\beta\ge0$, if (L$_\nu$) holds and, for every field $u_0$, every real $T'$ and every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$, the function $t\mapsto\norm{u(t)}_{H^1}^2$ is continuous on $[0,T']$ and at every $t\in[0,T')$ has a derivative $d$ within $[t,\infty)$ with $d\le\norm{u(t)}_{H^1}^2\bigl(-\alpha+\beta\norm{u(t)}_{H^1}^4\bigr)$, then for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$ with $\beta\norm{u_0}_{H^1}^4<\alpha$, and every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, $\Tstar(u_0)=\infty$; \lean{integrability_of_smallH1} states the same with conclusion: for every real $T$, $t\mapsto\norm{\omega(t)}_{L^\infty}$ is integrable on $[0,T]$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
Precisely, for $\nu>0$ let (L$_\nu$) be the statement: for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$, every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, and every real $T$ with $\Tstar(u_0)=T$, no real $M$ has $\norm{u(t)}_{H^1}^2\le M$ for all $t\in[0,T)$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{periodicTstar_eq_top_of_smallH1_ladyzhenskaya} states, with $K$ as above: for every $\nu>0$, if (L$_\nu$) holds, then for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$ with $\widehat{(u_0)}_{0,i}=0$ for every $i$ and $\frac{8K}{(4\pi^2\nu)^3}\norm{u_0}_{H^1}^4<2\pi^2\nu$, and every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, $\Tstar(u_0)=\infty$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{periodicTstar_eq_top_of_smallH1_of_rate} states: for every $\nu>0$ and all reals $\alpha$ and $\beta\ge0$, if (L$_\nu$) holds and, for every field $u_0$, every real $T'$ and every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ and $\widehat{(u_0)}_{0,i}=0$ for every $i$, every $t\in(0,T')$ has $\sum_{k,i}(1+\abs{k}^2)\,2\operatorname{Re}\bigl(\overline{\widehat{u(t)}_{k,i}}\,F_\nu(\widehat{u(t)})_{k,i}\bigr)\le\norm{u(t)}_{H^1}^2\bigl(-\alpha+\beta\norm{u(t)}_{H^1}^4\bigr)$, then for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$ with $\widehat{(u_0)}_{0,i}=0$ for every $i$ and $\beta\norm{u_0}_{H^1}^4<\alpha$, and every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, $\Tstar(u_0)=\infty$.
PAPER_QUOTE_END

Scope: this lock covers the claims listed in `TRUTH_GATE.lock` (`additional_locks`). It is not yet the
whole paper; the statements still outside every lock are listed there. (L_ν), the rate bound and the
Riccati inequality are hypotheses, not results; the paper records that the Riccati hypothesis with
`α > 0` is false for small constant flows. Nothing here proves Statement (B), global regularity, or
any Clay problem.
-/

namespace TruthGatePaper5

open FeffermanClayNS NavierStokes3D PeriodicNSContinuation TorusFourierNS TruthGate TruthGatePaper
  TruthGatePaper2 TruthGatePaper3 MeasureTheory

-- TRUTH-GATE LOCK BEGIN
/-! ### Paper-side notions (Mathlib only, plus the earlier locks' paper-side notions) -/

/-- Paper: (L_ν), a finite lifespan forces `‖u(t)‖²_{H¹}` to be unbounded on `[0, T)`. -/
def pH1Blowup (ν : ℝ) : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
    ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
      ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) →
        ¬ ∃ M : ℝ, ∀ t ∈ Set.Ico (0:ℝ) T, pHsNorm 1 (u t) ^ 2 ≤ M

/-- Paper: the zero-mean `H¹` rate bound with constants `α, β`. -/
def pRateBound (ν α β : ℝ) : Prop :=
  ∀ (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (T' : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), paperSolOn ν u₀ T' u p →
    (∀ i : Fin 3, pFC u₀ 0 i = 0) →
    ∀ t ∈ Set.Ioo (0:ℝ) T',
      ∑' q : (Fin 3 → ℤ) × Fin 3, (1 + ∑ j : Fin 3, ((q.1 j : ℝ)) ^ 2) *
          (2 * ((starRingEnd ℂ) (pFC (u t) q.1 q.2) * pNS ν (pFC (u t)) q.1 q.2).re) ≤
        pHsNorm 1 (u t) ^ 2 * (-α + β * pHsNorm 1 (u t) ^ 4)

/-- Paper: the (withdrawn) enstrophy Riccati inequality with constants `α, β`. -/
def pRiccati (ν α β : ℝ) : Prop :=
  ∀ (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (T' : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), paperSolOn ν u₀ T' u p →
    ContinuousOn (fun t => pHsNorm 1 (u t) ^ 2) (Set.Icc 0 T') ∧
      ∀ t ∈ Set.Ico (0:ℝ) T', ∃ d : ℝ,
        HasDerivWithinAt (fun t => pHsNorm 1 (u t) ^ 2) d (Set.Ici t) t ∧
          d ≤ pHsNorm 1 (u t) ^ 2 * (-α + β * pHsNorm 1 (u t) ^ 4)

/-! ### The claims -/

/-- `periodicTstar_eq_top_of_smallH1_ladyzhenskaya`. -/
def formal_claim_smallH1Lady : Prop :=
  ∀ ν : ℝ, 0 < ν → PeriodicH1BlowupCriterion ν →
    ∀ u₀ : VelocityField, IsPeriodicSmoothInitialData u₀ → (∀ i, fourierCoeffVF u₀ 0 i = 0) →
      ∀ (u : TimeDependentVelocity) (p : TimeDependentPressure), IsPeriodicMaximalSolution ν u₀ u p →
        8 * ladyK / (4 * Real.pi ^ 2 * ν) ^ 3 * h1Sq u₀ ^ 2 < 2 * Real.pi ^ 2 * ν →
        periodicTstar ν u₀ = ⊤
/-- Paper: (L_ν) and small zero-mean `H¹` data give `T* = ∞`, with the explicit `K`. -/
def paper_claim_smallH1Lady : Prop :=
  ∀ ν : ℝ, 0 < ν → pH1Blowup ν →
    ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
      (∀ i : Fin 3, pFC u₀ 0 i = 0) →
      8 * (256 * (8 * Real.pi) ^ 4 * (4 * 24000 ^ 2) * 6 ^ 6) / (4 * Real.pi ^ 2 * ν) ^ 3 *
          pHsNorm 1 u₀ ^ 4 < 2 * Real.pi ^ 2 * ν →
      ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p → paperTstar ν u₀ = ⊤

/-- `periodicTstar_eq_top_of_smallH1_of_rate`. -/
def formal_claim_smallH1Rate : Prop :=
  ∀ ν α β : ℝ, 0 < ν → 0 ≤ β → PeriodicEnstrophyRateBound ν α β → PeriodicH1BlowupCriterion ν →
    ∀ u₀ : VelocityField, IsPeriodicSmoothInitialData u₀ → (∀ i, fourierCoeffVF u₀ 0 i = 0) →
      ∀ (u : TimeDependentVelocity) (p : TimeDependentPressure), IsPeriodicMaximalSolution ν u₀ u p →
        β * h1Sq u₀ ^ 2 < α → periodicTstar ν u₀ = ⊤
/-- Paper: (L_ν) and the rate bound give `T* = ∞` for small zero-mean `H¹` data. -/
def paper_claim_smallH1Rate : Prop :=
  ∀ ν α β : ℝ, 0 < ν → 0 ≤ β → pH1Blowup ν → pRateBound ν α β →
    ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
      (∀ i : Fin 3, pFC u₀ 0 i = 0) → β * pHsNorm 1 u₀ ^ 4 < α →
      ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p → paperTstar ν u₀ = ⊤

/-- `periodicTstar_eq_top_of_smallH1`. -/
def formal_claim_smallH1Riccati : Prop :=
  ∀ ν α β : ℝ, 0 < ν → 0 ≤ β → PeriodicEnstrophyRiccati ν α β → PeriodicH1BlowupCriterion ν →
    ∀ u₀ : VelocityField, IsPeriodicSmoothInitialData u₀ →
      ∀ (u : TimeDependentVelocity) (p : TimeDependentPressure), IsPeriodicMaximalSolution ν u₀ u p →
        β * h1Sq u₀ ^ 2 < α → periodicTstar ν u₀ = ⊤
/-- Paper: (L_ν) and the Riccati inequality give `T* = ∞` for small `H¹` data. -/
def paper_claim_smallH1Riccati : Prop :=
  ∀ ν α β : ℝ, 0 < ν → 0 ≤ β → pH1Blowup ν → pRiccati ν α β →
    ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
      β * pHsNorm 1 u₀ ^ 4 < α →
      ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p → paperTstar ν u₀ = ⊤

/-- `integrability_of_smallH1`. -/
def formal_claim_smallH1Int : Prop :=
  ∀ ν α β : ℝ, 0 < ν → 0 ≤ β → PeriodicEnstrophyRiccati ν α β → PeriodicH1BlowupCriterion ν →
    ∀ u₀ : VelocityField, IsPeriodicSmoothInitialData u₀ →
      ∀ (u : TimeDependentVelocity) (p : TimeDependentPressure), IsPeriodicMaximalSolution ν u₀ u p →
        β * h1Sq u₀ ^ 2 < α →
        ∀ T : ℝ, IntegrableOn (fun t => vorticity_sup_norm (vorticity (u t))) (Set.Icc 0 T)
/-- Paper: the same hypotheses give integrability on every `[0, T]`. -/
def paper_claim_smallH1Int : Prop :=
  ∀ ν α β : ℝ, 0 < ν → 0 ≤ β → pH1Blowup ν → pRiccati ν α β →
    ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
      β * pHsNorm 1 u₀ ^ 4 < α →
      ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
        ∀ T : ℝ, MeasureTheory.IntegrableOn (fun t => ⨆ x, ‖paperCurl (u t) x‖) (Set.Icc 0 T)

/-! ### Bridges -/

theorem h1Sq_sq (v : VelocityField) : h1Sq v ^ 2 = pHsNorm 1 v ^ 4 := by
  rw [h1Sq_eq, ← pow_mul]

theorem blowup_iff (ν : ℝ) (hν : 0 < ν) : PeriodicH1BlowupCriterion ν ↔ pH1Blowup ν := by
  unfold PeriodicH1BlowupCriterion pH1Blowup
  constructor
  · intro h u₀ hd u p hm T hT
    have h1 := h hν u₀ ((data_iff' u₀).2 hd) u p ((maximal_iff ν u₀ u p).2 hm) T
      (by rw [TruthGate.tstar_eq]; exact hT)
    simpa only [h1Sq_eq] using h1
  · intro h _ u₀ hd u p hm T hT
    have h1 := h u₀ ((data_iff' u₀).1 hd) u p ((maximal_iff ν u₀ u p).1 hm) T
      (by rw [← TruthGate.tstar_eq]; exact hT)
    simpa only [h1Sq_eq] using h1

theorem rate_iff (ν α β : ℝ) (hν : 0 < ν) : PeriodicEnstrophyRateBound ν α β ↔ pRateBound ν α β := by
  unfold PeriodicEnstrophyRateBound pRateBound
  constructor
  · intro h u₀ T' u p hs h0 t ht
    have h1 := h hν u₀ u p T' ((TruthGate.solOn_iff ν u₀ T' u p).2 hs) h0 t ht
    simp only [ns_eq, fc_eq, rateOf_eq, pRate, pW_one, h1Sq_eq, ← pow_mul] at h1
    exact h1
  · intro h _ u₀ u p T' hs h0 t ht
    have h1 := h u₀ T' u p ((TruthGate.solOn_iff ν u₀ T' u p).1 hs) h0 t ht
    simp only [ns_eq, fc_eq, rateOf_eq, pRate, pW_one, h1Sq_eq, ← pow_mul]
    exact h1

theorem riccati_iff (ν α β : ℝ) (hν : 0 < ν) : PeriodicEnstrophyRiccati ν α β ↔ pRiccati ν α β := by
  unfold PeriodicEnstrophyRiccati pRiccati
  constructor
  · intro h u₀ T' u p hs
    have h1 := h hν u₀ u p T' ((TruthGate.solOn_iff ν u₀ T' u p).2 hs)
    simp only [h1Sq_eq, ← pow_mul] at h1
    exact h1
  · intro h _ u₀ u p T' hs
    have h1 := h u₀ T' u p ((TruthGate.solOn_iff ν u₀ T' u p).1 hs)
    simp only [h1Sq_eq, ← pow_mul]
    exact h1

/-! ### Correspondences -/

theorem intended_correspondence_smallH1Lady :
    formal_claim_smallH1Lady ↔ paper_claim_smallH1Lady := by
  constructor
  · intro h ν hν hL u₀ hd h0 hs u p hm
    rw [← TruthGate.tstar_eq]
    exact h ν hν ((blowup_iff ν hν).2 hL) u₀ ((data_iff' u₀).2 hd) h0 u p
      ((maximal_iff ν u₀ u p).2 hm) (by rw [h1Sq_sq, ladyK]; exact hs)
  · intro h ν hν hL u₀ hd h0 u p hm hs
    rw [TruthGate.tstar_eq]
    exact h ν hν ((blowup_iff ν hν).1 hL) u₀ ((data_iff' u₀).1 hd) h0
      (by rw [h1Sq_sq, ladyK] at hs; exact hs) u p ((maximal_iff ν u₀ u p).1 hm)

theorem intended_correspondence_smallH1Rate :
    formal_claim_smallH1Rate ↔ paper_claim_smallH1Rate := by
  constructor
  · intro h ν α β hν hβ hL hR u₀ hd h0 hs u p hm
    rw [← TruthGate.tstar_eq]
    exact h ν α β hν hβ ((rate_iff ν α β hν).2 hR) ((blowup_iff ν hν).2 hL) u₀
      ((data_iff' u₀).2 hd) h0 u p ((maximal_iff ν u₀ u p).2 hm) (by rw [h1Sq_sq]; exact hs)
  · intro h ν α β hν hβ hR hL u₀ hd h0 u p hm hs
    rw [TruthGate.tstar_eq]
    exact h ν α β hν hβ ((blowup_iff ν hν).1 hL) ((rate_iff ν α β hν).1 hR) u₀
      ((data_iff' u₀).1 hd) h0 (by rw [h1Sq_sq] at hs; exact hs) u p ((maximal_iff ν u₀ u p).1 hm)

theorem intended_correspondence_smallH1Riccati :
    formal_claim_smallH1Riccati ↔ paper_claim_smallH1Riccati := by
  constructor
  · intro h ν α β hν hβ hL hR u₀ hd hs u p hm
    rw [← TruthGate.tstar_eq]
    exact h ν α β hν hβ ((riccati_iff ν α β hν).2 hR) ((blowup_iff ν hν).2 hL) u₀
      ((data_iff' u₀).2 hd) u p ((maximal_iff ν u₀ u p).2 hm) (by rw [h1Sq_sq]; exact hs)
  · intro h ν α β hν hβ hR hL u₀ hd u p hm hs
    rw [TruthGate.tstar_eq]
    exact h ν α β hν hβ ((blowup_iff ν hν).1 hL) ((riccati_iff ν α β hν).1 hR) u₀
      ((data_iff' u₀).1 hd) (by rw [h1Sq_sq] at hs; exact hs) u p ((maximal_iff ν u₀ u p).1 hm)

theorem intended_correspondence_smallH1Int :
    formal_claim_smallH1Int ↔ paper_claim_smallH1Int := by
  constructor
  · intro h ν α β hν hβ hL hR u₀ hd hs u p hm T
    have h1 := h ν α β hν hβ ((riccati_iff ν α β hν).2 hR) ((blowup_iff ν hν).2 hL) u₀
      ((data_iff' u₀).2 hd) u p ((maximal_iff ν u₀ u p).2 hm) (by rw [h1Sq_sq]; exact hs) T
    simpa only [TruthGate.supNorm_eq] using h1
  · intro h ν α β hν hβ hR hL u₀ hd u p hm hs T
    have h1 := h ν α β hν hβ ((blowup_iff ν hν).1 hL) ((riccati_iff ν α β hν).1 hR) u₀
      ((data_iff' u₀).1 hd) (by rw [h1Sq_sq] at hs; exact hs) u p ((maximal_iff ν u₀ u p).1 hm) T
    simpa only [TruthGate.supNorm_eq] using h1
-- TRUTH-GATE LOCK END

theorem formal_claim_holds_smallH1Lady : formal_claim_smallH1Lady :=
  fun _ hν hL _ hu₀ h0 _ _ hm hs => periodicTstar_eq_top_of_smallH1_ladyzhenskaya hν hL hu₀ h0 hm hs
theorem paper_claim_holds_smallH1Lady : paper_claim_smallH1Lady :=
  intended_correspondence_smallH1Lady.mp formal_claim_holds_smallH1Lady

theorem formal_claim_holds_smallH1Rate : formal_claim_smallH1Rate :=
  fun _ _ _ hν hβ hR hL _ hu₀ h0 _ _ hm hs =>
    periodicTstar_eq_top_of_smallH1_of_rate hν hβ hR hL hu₀ h0 hm hs
theorem paper_claim_holds_smallH1Rate : paper_claim_smallH1Rate :=
  intended_correspondence_smallH1Rate.mp formal_claim_holds_smallH1Rate

theorem formal_claim_holds_smallH1Riccati : formal_claim_smallH1Riccati :=
  fun _ _ _ hν hβ hR hL _ hu₀ _ _ hm hs => periodicTstar_eq_top_of_smallH1 hν hβ hR hL hu₀ hm hs
theorem paper_claim_holds_smallH1Riccati : paper_claim_smallH1Riccati :=
  intended_correspondence_smallH1Riccati.mp formal_claim_holds_smallH1Riccati

theorem formal_claim_holds_smallH1Int : formal_claim_smallH1Int :=
  fun _ _ _ hν hβ hR hL _ hu₀ _ _ hm hs T => integrability_of_smallH1 hν hβ hR hL hu₀ hm hs T
theorem paper_claim_holds_smallH1Int : paper_claim_smallH1Int :=
  intended_correspondence_smallH1Int.mp formal_claim_holds_smallH1Int

end TruthGatePaper5
