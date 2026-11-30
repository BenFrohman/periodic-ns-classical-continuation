/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import PeriodicNSContinuation.SemanticsPaper2
import PeriodicNSContinuation.EnstrophyIdentity
import PeriodicNSContinuation.MeanConservation
import PeriodicNSContinuation.EnergyCancellation
import PeriodicNSContinuation.Ladyzhenskaya

/-!
# Truth Gate: additional lock "paper-statements-3" (see `TRUTH_GATE.md`)

PAPER_PATH: paper/periodic-ns-classical-continuation.tex
PAPER_SHA256: 36443f74077c0832a3f3ece15ef39c9689dc2b807b16d45d17f4a0f81fb76c63
PAPER_SECTION: Section "Further reductions of the open hypothesis (work in progress)"

Each claim `X` has `formal_claim_X` (the statement of the repository theorem),
`paper_claim_X` (an independent transcription of the quoted paper sentence, using only Mathlib and
the paper-side notions of the main lock and of the locks "paper-statements" and
"paper-statements-2"), and `intended_correspondence_X : formal_claim_X ↔ paper_claim_X`.

The quoted sentences (verbatim from the paper):

PAPER_QUOTE_BEGIN
\item \lean{periodicEnstrophyIdentity} (\file{EnstrophyIdentity.lean}, proved, \textbf{no hypotheses}): the $\TT$ enstrophy ($H^1$) energy identity, the $s=1$ case of the $H^s$ identity~\eqref{eq:hs-identity}. Precisely: for every $\nu>0$, the $H^s$ identity of Section~\ref{sec:proved}, in the form stated there (not the formal splitting~\eqref{eq:hs-identity}), holds with $s=1$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
Precisely, \lean{periodicMeanConservation} states: for every $\nu>0$, every field $u_0$ and every pair $(u,p)$ that is a smooth periodic solution on $[0,T]$ with data $u_0$, if $\widehat{(u_0)}_{0,i}=0$ for every $i$, then $\widehat{u(t)}_{0,i}=0$ for every $t\in[0,T]$ and every $i$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{periodicH1TrilinearBound} states, with $K=256\,(8\pi)^4\cdot4\cdot24000^2\cdot6^6$: for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $v$ with $\hat v_{0,i}=0$ for every $i$, the family $(1+\abs{k}^2)\,2\operatorname{Re}\bigl(\overline{\hat v_{k,i}}\,F_0(\hat v)_{k,i}\bigr)$ is summable over $(k,i)$ and $\max(N_1(v),0)^4\le K\norm{v}_{H^2}^6\norm{v}_{H^1}^6$, where $N_1(v)$ is the nonlinear rate of $v$ at order $1$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
Precisely, \lean{periodicNonlinearEnergyCancellation} states: for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $v$, the family $2\operatorname{Re}\bigl(\overline{\hat v_{k,i}}\,F_0(\hat v)_{k,i}\bigr)$ is summable over $(k,i)$ and its sum is $0$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
Consequently \lean{periodicEnstrophyTimeIntegrable} proves \lean{PeriodicEnstrophyTimeIntegrable} with no hypothesis. It states: for every $\nu>0$, every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$, every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, and every real $T$ with $\Tstar(u_0)=T$, there is a function $G\colon\mathbb{R}\to\mathbb{R}$, continuous on $[0,T]$, whose derivative at every $t\in(0,T)$ is $\norm{u(t)}_{H^1}^2$.
PAPER_QUOTE_END


Nothing here proves Statement (B), global regularity, or any Clay problem.
-/

namespace TruthGatePaper3

open FeffermanClayNS NavierStokes3D PeriodicNSContinuation TorusFourierNS TruthGate TruthGatePaper
  TruthGatePaper2 MeasureTheory

-- TRUTH-GATE LOCK BEGIN
/-! ### The claims -/

/-- `periodicEnstrophyIdentity`. -/
def formal_claim_enstrophyId : Prop := ∀ ν : ℝ, PeriodicFourierHsEnergyIdentity ν 1
/-- Paper: for every `ν > 0`, the `H^s` identity holds with `s = 1`. -/
def paper_claim_enstrophyId : Prop := ∀ ν : ℝ, 0 < ν → pHsId ν 1

/-- `periodicMeanConservation`. -/
def formal_claim_meanCons : Prop := ∀ ν : ℝ, PeriodicMeanConservation ν
/-- Paper: for `ν > 0`, a zero-mean datum gives a zero-mean solution on `[0,T]`. -/
def paper_claim_meanCons : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (T : ℝ), paperSolOn ν u₀ T u p →
    (∀ i : Fin 3, pFC u₀ 0 i = 0) → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i : Fin 3, pFC (u t) 0 i = 0

/-- `periodicNonlinearEnergyCancellation`. -/
def formal_claim_energyCancel : Prop := PeriodicNonlinearEnergyCancellation
/-- Paper: the family `2 Re(conj(v̂_{k,i}) F₀(v̂)_{k,i})` is summable with sum `0`. -/
def paper_claim_energyCancel : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum v →
    Summable (fun q : (Fin 3 → ℤ) × Fin 3 =>
      2 * ((starRingEnd ℂ) (pFC v q.1 q.2) * pNS 0 (pFC v) q.1 q.2).re) ∧
    ∑' q : (Fin 3 → ℤ) × Fin 3, 2 * ((starRingEnd ℂ) (pFC v q.1 q.2) * pNS 0 (pFC v) q.1 q.2).re = 0

/-- `periodicEnstrophyTimeIntegrable`. -/
def formal_claim_enstrophyTimeInt : Prop := ∀ ν : ℝ, PeriodicEnstrophyTimeIntegrable ν
/-- Paper: `t ↦ ‖u(t)‖²_{H¹}` has a primitive continuous on `[0,T]`, `T = T*(u₀)` real. -/
def paper_claim_enstrophyTimeInt : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
    ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
      ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) →
        ∃ G : ℝ → ℝ, ContinuousOn G (Set.Icc 0 T) ∧
          ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt G (pHsNorm 1 (u t) ^ 2) t

/-- `periodicH1TrilinearBound`. -/
def formal_claim_h1Trilinear : Prop := PeriodicH1TrilinearBound ladyK
/-- Paper: `max(N₁(v),0)⁴ ≤ K ‖v‖⁶_{H²} ‖v‖⁶_{H¹}` for zero-mean data, with the explicit `K`. -/
def paper_claim_h1Trilinear : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum v →
    (∀ i : Fin 3, pFC v 0 i = 0) →
    Summable (fun q : (Fin 3 → ℤ) × Fin 3 => (1 + ∑ j : Fin 3, ((q.1 j : ℝ)) ^ 2) *
      (2 * ((starRingEnd ℂ) (pFC v q.1 q.2) * pNS 0 (pFC v) q.1 q.2).re)) ∧
    max (∑' q : (Fin 3 → ℤ) × Fin 3, (1 + ∑ j : Fin 3, ((q.1 j : ℝ)) ^ 2) *
      (2 * ((starRingEnd ℂ) (pFC v q.1 q.2) * pNS 0 (pFC v) q.1 q.2).re)) 0 ^ 4 ≤
      256 * (8 * Real.pi) ^ 4 * (4 * 24000 ^ 2) * 6 ^ 6 * pHsNorm 2 v ^ 6 * pHsNorm 1 v ^ 6

/-! ### Bridges -/

theorem pW_zero (k : Fin 3 → ℤ) : pW 0 k = 1 := by
  unfold pW
  exact Real.rpow_zero _

theorem pW_one (k : Fin 3 → ℤ) : pW 1 k = 1 + ∑ j : Fin 3, ((k j : ℝ)) ^ 2 := by
  unfold pW
  exact Real.rpow_one _

theorem hsSq_nonneg' (s : ℝ) (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ pHsSq s v :=
  tsum_nonneg fun q => by unfold pW; positivity

theorem hsNorm_sq (s : ℝ) (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    pHsNorm s v ^ 2 = pHsSq s v := by
  unfold pHsNorm
  exact Real.sq_sqrt (hsSq_nonneg' s v)

theorem hsNorm_six (s : ℝ) (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    pHsNorm s v ^ 6 = pHsSq s v ^ 3 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hsNorm_sq]

theorem h1Sq_eq (v : VelocityField) : h1Sq v = pHsNorm 1 v ^ 2 := by
  rw [hsNorm_sq]
  exact hsSq_eq 1 v

/-! ### Correspondences -/

theorem intended_correspondence_enstrophyId :
    formal_claim_enstrophyId ↔ paper_claim_enstrophyId := by
  constructor
  · intro h ν hν
    exact (hsid_iff ν 1).1 (h ν) hν
  · intro h ν
    exact (hsid_iff ν 1).2 (h ν)

theorem intended_correspondence_meanCons : formal_claim_meanCons ↔ paper_claim_meanCons := by
  constructor
  · intro h ν hν u₀ u p T hs h0 t ht i
    have h1 := h ν hν u₀ u p T ((TruthGate.solOn_iff ν u₀ T u p).2 hs) h0 t ht i
    simp only [fc_eq] at h1
    exact h1
  · intro h ν hν u₀ u p T hs h0 t ht i
    have h1 := h ν hν u₀ u p T ((TruthGate.solOn_iff ν u₀ T u p).1 hs) h0 t ht i
    simp only [fc_eq]
    exact h1

theorem intended_correspondence_energyCancel :
    formal_claim_energyCancel ↔ paper_claim_energyCancel := by
  unfold formal_claim_energyCancel paper_claim_energyCancel PeriodicNonlinearEnergyCancellation
  constructor
  · intro h v hv
    have h1 := h v ((data_iff' v).2 hv)
    simp only [nl_eq, fc_eq, TruthGatePaper2.sobW_eq, rateOf_eq, pRate, pW_zero, one_mul] at h1
    exact h1
  · intro h v hv
    have h1 := h v ((data_iff' v).1 hv)
    simp only [nl_eq, fc_eq, TruthGatePaper2.sobW_eq, rateOf_eq, pRate, pW_zero, one_mul]
    exact h1

theorem intended_correspondence_enstrophyTimeInt :
    formal_claim_enstrophyTimeInt ↔ paper_claim_enstrophyTimeInt := by
  unfold formal_claim_enstrophyTimeInt paper_claim_enstrophyTimeInt PeriodicEnstrophyTimeIntegrable
  constructor
  · intro h ν hν u₀ hd u p hm T hT
    have h1 := h ν hν u₀ ((data_iff' u₀).2 hd) u p ((maximal_iff ν u₀ u p).2 hm) T
      (by rw [TruthGate.tstar_eq]; exact hT)
    simp only [h1Sq_eq] at h1
    exact h1
  · intro h ν hν u₀ hd u p hm T hT
    have h1 := h ν hν u₀ ((data_iff' u₀).1 hd) u p ((maximal_iff ν u₀ u p).1 hm) T
      (by rw [← TruthGate.tstar_eq]; exact hT)
    simp only [h1Sq_eq]
    exact h1

theorem intended_correspondence_h1Trilinear :
    formal_claim_h1Trilinear ↔ paper_claim_h1Trilinear := by
  unfold formal_claim_h1Trilinear paper_claim_h1Trilinear PeriodicH1TrilinearBound
  constructor
  · intro h v hv h0
    have h1 := h v ((data_iff' v).2 hv) h0
    simp only [nl_eq, fc_eq, TruthGatePaper2.sobW_eq, rateOf_eq, pRate, pW_one, hsSq_eq, ladyK] at h1
    simp only [hsNorm_six]
    exact h1
  · intro h v hv h0
    have h1 := h v ((data_iff' v).1 hv) h0
    simp only [hsNorm_six] at h1
    simp only [nl_eq, fc_eq, TruthGatePaper2.sobW_eq, rateOf_eq, pRate, pW_one, hsSq_eq, ladyK]
    exact h1
-- TRUTH-GATE LOCK END

theorem formal_claim_holds_enstrophyId : formal_claim_enstrophyId := periodicEnstrophyIdentity
theorem paper_claim_holds_enstrophyId : paper_claim_enstrophyId :=
  intended_correspondence_enstrophyId.mp formal_claim_holds_enstrophyId

theorem formal_claim_holds_meanCons : formal_claim_meanCons := periodicMeanConservation
theorem paper_claim_holds_meanCons : paper_claim_meanCons :=
  intended_correspondence_meanCons.mp formal_claim_holds_meanCons

theorem formal_claim_holds_energyCancel : formal_claim_energyCancel :=
  periodicNonlinearEnergyCancellation
theorem paper_claim_holds_energyCancel : paper_claim_energyCancel :=
  intended_correspondence_energyCancel.mp formal_claim_holds_energyCancel

theorem formal_claim_holds_enstrophyTimeInt : formal_claim_enstrophyTimeInt :=
  periodicEnstrophyTimeIntegrable
theorem paper_claim_holds_enstrophyTimeInt : paper_claim_enstrophyTimeInt :=
  intended_correspondence_enstrophyTimeInt.mp formal_claim_holds_enstrophyTimeInt

theorem formal_claim_holds_h1Trilinear : formal_claim_h1Trilinear := periodicH1TrilinearBound
theorem paper_claim_holds_h1Trilinear : paper_claim_h1Trilinear :=
  intended_correspondence_h1Trilinear.mp formal_claim_holds_h1Trilinear

end TruthGatePaper3
