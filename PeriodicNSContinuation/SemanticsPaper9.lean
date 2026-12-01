/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import PeriodicNSContinuation.SemanticsPaper7
import PeriodicNSContinuation.SemanticsPaper8
import PeriodicNSContinuation.BendingRate

/-!
# Truth Gate: additional lock "paper-statements-9" (see `TRUTH_GATE.md`)

PAPER_PATH: paper/periodic-ns-classical-continuation.tex
PAPER_SHA256: 784dddb5c49f0d0198222830af7abcf341b63500bb317050b29695907c05505d
PAPER_SECTION: Section "Further reductions of the open hypothesis (work in progress)", bending rate
and Leray / analytic CF breakdown

Each claim `X` has `formal_claim_X` (the statement of the repository theorem),
`paper_claim_X` (an independent transcription of the quoted paper sentence, using only Mathlib,
the paper-side notions of the earlier locks, and the paper-side notions defined below: `pOrthStrain`,
`pOrthBdd`, `pA` (A_ν), `pB` (B_ν), `pG1` (G¹_ν), `pH` (H_ν), `pE` (E_ν)), and
`intended_correspondence_X : formal_claim_X ↔ paper_claim_X`.

The quoted sentences (verbatim from the paper):

PAPER_QUOTE_BEGIN
Precisely, for a field $v$ and a point $x$ let $\tau=\abs{\omega}^{-1}\omega$ with $\omega=(\nabla\times v)(x)$ ($\tau=0$ where $\omega=0$) and $S=\frac12\bigl(Dv(x)+Dv(x)^{*}\bigr)$; the \emph{orthogonal strain} of $v$ at $x$ is $(I-\tau\otimes\tau)S\tau=S\tau-(\tau\cdot S\tau)\,\tau$. Say that $u$ has \emph{bounded orthogonal strain on $[0,T)$} if there are reals $\Lambda>0$ and $C$ such that the orthogonal strain of $u(t)$ at $x$ has norm at most $C$ for every $t\in[0,T)$ and every $x\in\mathbb{R}^3$ with $\abs{\omega(t)(x)}\ge\Lambda$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
For $\nu>0$ let (A$_\nu$) be the statement: for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$, every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, and every real $T$ with $\Tstar(u_0)=T$, $u$ has bounded orthogonal strain on $[0,T)$; let (B$_\nu$) be the statement: for every such $u_0$, $(u,p)$ and $T$, if $u$ has bounded orthogonal strain on $[0,T)$, then $u$ has $\frac12$-H\"older direction on $[0,T)$; and let (G$^1_\nu$) be the statement: for every such $u_0$, $(u,p)$ and $T$ such that $u$ has $\frac12$-H\"older direction on $[0,T)$, there are functions $g,G\colon\mathbb{R}\to\mathbb{R}$ with $G$ continuous on $[0,T]$, $G$ having derivative $g(t)$ at every $t\in(0,T)$, and $\sum_{k,i}(1+\abs{k}^2)\,2\operatorname{Re}\bigl(\overline{\widehat{u(t)}_{k,i}}\,F_\nu(\widehat{u(t)})_{k,i}\bigr)\le g(t)\norm{u(t)}_{H^1}^2$ for all $t\in(0,T)$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{periodicDirectionRegularity_of_bending} states: for every real $\nu$, if (A$_\nu$) and (B$_\nu$) hold when $\nu>0$, then (R$_\nu$) holds when $\nu>0$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{periodicDirectionCriterion_of_growthL1} states: for every real $\nu$, if (G$^1_\nu$) and (L$_\nu$) hold when $\nu>0$, then (D$_\nu$) holds when $\nu>0$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
For $\nu>0$ let (H$_\nu$) be the statement: for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$, every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, and every real $T$ with $\Tstar(u_0)=T$ such that $u$ has $\frac12$-H\"older direction on $[0,T)$, some real $K$ has $\sum_{k,i}(1+\abs{k}^2)\,2\operatorname{Re}\bigl(\overline{\widehat{u(t)}_{k,i}}\,F_\nu(\widehat{u(t)})_{k,i}\bigr)\le\bigl(K\norm{u(t)}_{H^1}^2\bigr)\norm{u(t)}_{H^1}^2$ for all $t\in(0,T)$; and let (E$_\nu$) be the statement: for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$, every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, and every real $T$ with $\Tstar(u_0)=T$, there is a function $G\colon\mathbb{R}\to\mathbb{R}$, continuous on $[0,T]$, with derivative $\norm{u(t)}_{H^1}^2$ at every $t\in(0,T)$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{periodicDirectionEnstrophyGrowthL1_of_holderStretching} states: for every real $\nu$, if (H$_\nu$) and (E$_\nu$) hold when $\nu>0$, then (G$^1_\nu$) holds when $\nu>0$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{periodicBKMIntegrability_of_classical_bending} states: for every real $\nu$, if (H$_\nu$), (E$_\nu$), (A$_\nu$) and (B$_\nu$) hold when $\nu>0$ and (S$^2_\nu$) and (S$^3_\nu$) hold, then the hypothesis \lean{PeriodicBKMIntegrability}~$\nu$ holds in the form stated in Section~\ref{sec:conditional}.
PAPER_QUOTE_END

Scope: this lock covers the claims listed in `TRUTH_GATE.lock` (`additional_locks`). It is not yet the
whole paper; the statements still outside every lock are listed there. (A_ν), (B_ν), (G¹_ν), (H_ν),
(S²_ν), (S³_ν) are open hypotheses and (L_ν), (E_ν) are hypotheses here, not results. Nothing here
proves Statement (B), global regularity, or any Clay problem.
-/

namespace TruthGatePaper9

open FeffermanClayNS NavierStokes3D PeriodicNSContinuation TorusFourierNS TruthGate TruthGatePaper
  TruthGatePaper2 TruthGatePaper3 TruthGatePaper5 TruthGatePaper6 TruthGatePaper8 MeasureTheory

-- TRUTH-GATE LOCK BEGIN
/-! ### Paper-side notions (Mathlib only, plus the earlier locks' paper-side notions) -/

/-- Paper: the orthogonal strain `(I - τ⊗τ) S τ` of `v` at `x`, `τ = |ω|⁻¹ ω`, `S = ½(Dv + Dv*)`. -/
noncomputable def pOrthStrain (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1/2 : ℝ) • (fderiv ℝ v x (‖paperCurl v x‖⁻¹ • paperCurl v x) +
      ContinuousLinearMap.adjoint (fderiv ℝ v x) (‖paperCurl v x‖⁻¹ • paperCurl v x)) -
    inner ℝ (‖paperCurl v x‖⁻¹ • paperCurl v x)
      ((1/2 : ℝ) • (fderiv ℝ v x (‖paperCurl v x‖⁻¹ • paperCurl v x) +
        ContinuousLinearMap.adjoint (fderiv ℝ v x) (‖paperCurl v x‖⁻¹ • paperCurl v x))) •
      (‖paperCurl v x‖⁻¹ • paperCurl v x)

/-- Paper: `u` has bounded orthogonal strain on `[0, T)`. -/
def pOrthBdd (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (T : ℝ) : Prop :=
  ∃ Λ C : ℝ, 0 < Λ ∧ ∀ t ∈ Set.Ico (0:ℝ) T, ∀ x : EuclideanSpace ℝ (Fin 3),
    Λ ≤ ‖paperCurl (u t) x‖ → ‖pOrthStrain (u t) x‖ ≤ C

/-- Paper: (A_ν). -/
def pA (ν : ℝ) : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
    ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
      ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) → pOrthBdd u T

/-- Paper: (B_ν). -/
def pB (ν : ℝ) : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
    ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
      ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) → pOrthBdd u T → pHolderDir u T

/-- Paper: (G¹_ν). -/
def pG1 (ν : ℝ) : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
    ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
      ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) → pHolderDir u T →
        ∃ g G : ℝ → ℝ, ContinuousOn G (Set.Icc 0 T) ∧
          (∀ t ∈ Set.Ioo (0:ℝ) T, HasDerivAt G (g t) t) ∧
          ∀ t ∈ Set.Ioo (0:ℝ) T,
            ∑' q : (Fin 3 → ℤ) × Fin 3, (1 + ∑ j : Fin 3, ((q.1 j : ℝ)) ^ 2) *
                (2 * ((starRingEnd ℂ) (pFC (u t) q.1 q.2) * pNS ν (pFC (u t)) q.1 q.2).re) ≤
              g t * pHsNorm 1 (u t) ^ 2

/-- Paper: (H_ν). -/
def pH (ν : ℝ) : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
    ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
      ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) → pHolderDir u T →
        ∃ K : ℝ, ∀ t ∈ Set.Ioo (0:ℝ) T,
          ∑' q : (Fin 3 → ℤ) × Fin 3, (1 + ∑ j : Fin 3, ((q.1 j : ℝ)) ^ 2) *
              (2 * ((starRingEnd ℂ) (pFC (u t) q.1 q.2) * pNS ν (pFC (u t)) q.1 q.2).re) ≤
            (K * pHsNorm 1 (u t) ^ 2) * pHsNorm 1 (u t) ^ 2

/-- Paper: (E_ν). -/
def pE (ν : ℝ) : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
    ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
      ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) →
        ∃ G : ℝ → ℝ, ContinuousOn G (Set.Icc 0 T) ∧
          ∀ t ∈ Set.Ioo (0:ℝ) T, HasDerivAt G (pHsNorm 1 (u t) ^ 2) t

/-! ### The claims -/

/-- `periodicDirectionRegularity_of_bending`. -/
def formal_claim_dirRegOfBending : Prop :=
  ∀ ν : ℝ, PeriodicBendingRateHiddenProperty ν → PeriodicDirectionRegularity ν
/-- Paper: (A_ν) and (B_ν) give (R_ν). -/
def paper_claim_dirRegOfBending : Prop :=
  ∀ ν : ℝ, (0 < ν → pA ν) → (0 < ν → pB ν) → (0 < ν → pDirReg ν)

/-- `periodicDirectionCriterion_of_growthL1`. -/
def formal_claim_dirCritOfGrowthL1 : Prop :=
  ∀ ν : ℝ, PeriodicDirectionEnstrophyGrowthL1 ν → PeriodicH1BlowupCriterion ν →
    PeriodicDirectionCriterion ν
/-- Paper: (G¹_ν) and (L_ν) give (D_ν). -/
def paper_claim_dirCritOfGrowthL1 : Prop :=
  ∀ ν : ℝ, (0 < ν → pG1 ν) → (0 < ν → pH1Blowup ν) → (0 < ν → pDirCrit ν)

/-- `periodicDirectionEnstrophyGrowthL1_of_holderStretching`. -/
def formal_claim_g1OfHolder : Prop :=
  ∀ ν : ℝ, PeriodicHolderStretchingEstimate ν → PeriodicEnstrophyTimeIntegrable ν →
    PeriodicDirectionEnstrophyGrowthL1 ν
/-- Paper: (H_ν) and (E_ν) give (G¹_ν). -/
def paper_claim_g1OfHolder : Prop :=
  ∀ ν : ℝ, (0 < ν → pH ν) → (0 < ν → pE ν) → (0 < ν → pG1 ν)

/-- `periodicBKMIntegrability_of_classical_bending`. -/
def formal_claim_bkmOfClassicalBending : Prop :=
  ∀ ν : ℝ, PeriodicHolderStretchingEstimate ν → PeriodicEnstrophyTimeIntegrable ν →
    PeriodicH2SmoothingRate ν → PeriodicH3SmoothingRate ν → PeriodicBendingRateHiddenProperty ν →
    PeriodicBKMIntegrability ν
/-- Paper: (H_ν), (E_ν), (A_ν), (B_ν), (S²_ν), (S³_ν) give the hypothesis. -/
def paper_claim_bkmOfClassicalBending : Prop :=
  ∀ ν : ℝ, (0 < ν → pH ν) → (0 < ν → pE ν) → (0 < ν → pA ν) → (0 < ν → pB ν) →
    pS2 ν → pS3 ν → paperBKMInt ν

/-! ### Bridges -/

theorem orth_eq (v : VelocityField) (x : EuclideanSpace ℝ (Fin 3)) :
    orthogonalStrain v x = pOrthStrain v x := rfl

theorem orthBdd_iff (u : TimeDependentVelocity) (T : ℝ) : OrthogonalStrainBounded u T ↔ pOrthBdd u T :=
  Iff.rfl

theorem gen_iff {P : VelocityField → TimeDependentVelocity → ℝ → Prop}
    {Q : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) → (ℝ → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3)) → ℝ → Prop}
    (hPQ : ∀ u₀ u T, P u₀ u T ↔ Q u₀ u T) (ν : ℝ) :
    (0 < ν → ∀ u₀ : VelocityField, IsPeriodicSmoothInitialData u₀ →
      ∀ (u : TimeDependentVelocity) (p : TimeDependentPressure), IsPeriodicMaximalSolution ν u₀ u p →
        ∀ T : ℝ, periodicTstar ν u₀ = (T : EReal) → P u₀ u T) ↔
    (0 < ν → ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
      ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
        ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) → Q u₀ u T) := by
  constructor
  · intro h hν u₀ hd u p hm T hT
    exact (hPQ u₀ u T).1 (h hν u₀ ((data_iff' u₀).2 hd) u p ((maximal_iff ν u₀ u p).2 hm) T
      (by rw [TruthGate.tstar_eq]; exact hT))
  · intro h hν u₀ hd u p hm T hT
    exact (hPQ u₀ u T).2 (h hν u₀ ((data_iff' u₀).1 hd) u p ((maximal_iff ν u₀ u p).1 hm) T
      (by rw [← TruthGate.tstar_eq]; exact hT))

theorem a_iff (ν : ℝ) : PeriodicOrthogonalStrainControl ν ↔ (0 < ν → pA ν) :=
  gen_iff (P := fun _ u T => OrthogonalStrainBounded u T) (Q := fun _ u T => pOrthBdd u T)
    (fun _ u T => orthBdd_iff u T) ν

theorem b_iff (ν : ℝ) : OrthogonalStrainToDirectionHolder ν ↔ (0 < ν → pB ν) :=
  gen_iff (P := fun _ u T => OrthogonalStrainBounded u T → VortDirHolderHalf u T)
    (Q := fun _ u T => pOrthBdd u T → pHolderDir u T)
    (fun _ u T => imp_congr (orthBdd_iff u T) (holder_iff u T)) ν

theorem g1_iff (ν : ℝ) : PeriodicDirectionEnstrophyGrowthL1 ν ↔ (0 < ν → pG1 ν) := by
  refine gen_iff (fun _ u T => imp_congr (holder_iff u T) ?_) ν
  simp only [ns_eq, fc_eq, rateOf_eq, pRate, pW_one, h1Sq_eq]

theorem h_iff (ν : ℝ) : PeriodicHolderStretchingEstimate ν ↔ (0 < ν → pH ν) := by
  refine gen_iff (fun _ u T => imp_congr (holder_iff u T) ?_) ν
  simp only [ns_eq, fc_eq, rateOf_eq, pRate, pW_one, h1Sq_eq]

theorem e_iff (ν : ℝ) : PeriodicEnstrophyTimeIntegrable ν ↔ (0 < ν → pE ν) := by
  refine gen_iff (fun _ u T => ?_) ν
  simp only [h1Sq_eq]

theorem bend_iff (ν : ℝ) :
    PeriodicBendingRateHiddenProperty ν ↔ ((0 < ν → pA ν) ∧ (0 < ν → pB ν)) := by
  unfold PeriodicBendingRateHiddenProperty
  rw [a_iff, b_iff]

/-! ### Correspondences -/

theorem intended_correspondence_dirRegOfBending :
    formal_claim_dirRegOfBending ↔ paper_claim_dirRegOfBending := by
  constructor
  · intro h ν hA hB
    exact (dirReg_iff ν).1 (h ν ((bend_iff ν).2 ⟨hA, hB⟩))
  · intro h ν hb
    obtain ⟨hA, hB⟩ := (bend_iff ν).1 hb
    exact (dirReg_iff ν).2 (h ν hA hB)

theorem intended_correspondence_dirCritOfGrowthL1 :
    formal_claim_dirCritOfGrowthL1 ↔ paper_claim_dirCritOfGrowthL1 := by
  constructor
  · intro h ν hG hL
    exact (dirCrit_iff ν).1 (h ν ((g1_iff ν).2 hG) ((TruthGatePaper7.blowup_iff' ν).2 hL))
  · intro h ν hG hL
    exact (dirCrit_iff ν).2 (h ν ((g1_iff ν).1 hG) ((TruthGatePaper7.blowup_iff' ν).1 hL))

theorem intended_correspondence_g1OfHolder :
    formal_claim_g1OfHolder ↔ paper_claim_g1OfHolder := by
  constructor
  · intro h ν hH hE
    exact (g1_iff ν).1 (h ν ((h_iff ν).2 hH) ((e_iff ν).2 hE))
  · intro h ν hH hE
    exact (g1_iff ν).2 (h ν ((h_iff ν).1 hH) ((e_iff ν).1 hE))

theorem intended_correspondence_bkmOfClassicalBending :
    formal_claim_bkmOfClassicalBending ↔ paper_claim_bkmOfClassicalBending := by
  constructor
  · intro h ν hH hE hA hB h2 h3
    exact (TruthGate.bkmInt_iff ν).1 (h ν ((h_iff ν).2 hH) ((e_iff ν).2 hE) ((s2_iff ν).2 h2)
      ((s3_iff ν).2 h3) ((bend_iff ν).2 ⟨hA, hB⟩))
  · intro h ν hH hE h2 h3 hb
    obtain ⟨hA, hB⟩ := (bend_iff ν).1 hb
    exact (TruthGate.bkmInt_iff ν).2 (h ν ((h_iff ν).1 hH) ((e_iff ν).1 hE) hA hB
      ((s2_iff ν).1 h2) ((s3_iff ν).1 h3))
-- TRUTH-GATE LOCK END

theorem formal_claim_holds_dirRegOfBending : formal_claim_dirRegOfBending :=
  fun _ h => periodicDirectionRegularity_of_bending h
theorem paper_claim_holds_dirRegOfBending : paper_claim_dirRegOfBending :=
  intended_correspondence_dirRegOfBending.mp formal_claim_holds_dirRegOfBending

theorem formal_claim_holds_dirCritOfGrowthL1 : formal_claim_dirCritOfGrowthL1 :=
  fun _ hG hL => periodicDirectionCriterion_of_growthL1 hG hL
theorem paper_claim_holds_dirCritOfGrowthL1 : paper_claim_dirCritOfGrowthL1 :=
  intended_correspondence_dirCritOfGrowthL1.mp formal_claim_holds_dirCritOfGrowthL1

theorem formal_claim_holds_g1OfHolder : formal_claim_g1OfHolder :=
  fun _ hS hI => periodicDirectionEnstrophyGrowthL1_of_holderStretching hS hI
theorem paper_claim_holds_g1OfHolder : paper_claim_g1OfHolder :=
  intended_correspondence_g1OfHolder.mp formal_claim_holds_g1OfHolder

theorem formal_claim_holds_bkmOfClassicalBending : formal_claim_bkmOfClassicalBending :=
  fun _ hS hI h2 h3 hB => periodicBKMIntegrability_of_classical_bending hS hI h2 h3 hB
theorem paper_claim_holds_bkmOfClassicalBending : paper_claim_bkmOfClassicalBending :=
  intended_correspondence_bkmOfClassicalBending.mp formal_claim_holds_bkmOfClassicalBending

end TruthGatePaper9
