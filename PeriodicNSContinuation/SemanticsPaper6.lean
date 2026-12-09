/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import PeriodicNSContinuation.SemanticsPaper4
import PeriodicNSContinuation.TetherClaimAttack

/-!
# Truth Gate: additional lock "paper-statements-6" (see `TRUTH_GATE.md`)

PAPER_PATH: paper/periodic-ns-classical-continuation.tex
PAPER_SHA256: 2fb2e6869d1906e2f465ec205687c4d722ed9110344edfae9571c756226acb1b
PAPER_SECTION: Section "Further reductions of the open hypothesis (work in progress)", tether claim
and direction route

Each claim `X` has `formal_claim_X` (the statement of the repository theorem),
`paper_claim_X` (an independent transcription of the quoted paper sentence, using only Mathlib,
the paper-side notions of the earlier locks, and the paper-side notions `pTether` (the paper's
(T_ν)), `pHolderDir`, `pDirCrit` (D_ν) and `pDirReg` (R_ν) defined below), and
`intended_correspondence_X : formal_claim_X ↔ paper_claim_X`.

The quoted sentences (verbatim from the paper):

PAPER_QUOTE_BEGIN
Precisely, for $\nu>0$ let (T$_\nu$) be the statement: for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$ there are reals $C$ and $\kappa>0$ such that for every real $T'$ and every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$, at every $t\in[0,T')$ the function $s\mapsto\norm{\omega(s)}_{L^\infty}$ has a derivative $d$ within $[t,\infty)$ with $d\le C\norm{\omega(t)}_{L^\infty}^2-\kappa\norm{\omega(t)}_{L^\infty}^3$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{periodicVorticityAPrioriBound_of_tetherCubicRate} states: for every real $\nu$, if (T$_\nu$) holds when $\nu>0$, then, when $\nu>0$, for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$, every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, and every real $T$ with $\Tstar(u_0)=T$, some real $M$ has $\norm{\omega(t)}_{L^\infty}\le M$ for all $t\in[0,T)$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{clay_B_exact_of_tetherCubicRate} states: for every real $\nu$, if (T$_\nu$) holds when $\nu>0$, then, when $\nu>0$, Statement~(B) holds for $\nu$, read in the model of Section~\ref{sec:model}.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
Precisely, say that $u$ has \emph{$\frac12$-H\"older direction on $[0,T)$} if there are reals $\Omega>0$ and $K$ with $\bigl\lvert\frac{\omega(t)(x)}{\abs{\omega(t)(x)}}-\frac{\omega(t)(y)}{\abs{\omega(t)(y)}}\bigr\rvert\le K\abs{x-y}^{1/2}$ for all $t\in[0,T)$ and all $x,y\in\mathbb{R}^3$ with $\abs{\omega(t)(x)}\ge\Omega$ and $\abs{\omega(t)(y)}\ge\Omega$. For $\nu>0$ let (D$_\nu$) be the statement: for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$, every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, and every real $T$ with $\Tstar(u_0)=T$, $u$ does not have $\frac12$-H\"older direction on $[0,T)$; and let (R$_\nu$) be the same statement with ``does not have'' replaced by ``has''.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{integrability_of_directionCriterion} states: for every $\nu>0$, if (D$_\nu$) holds, then for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$ and every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$ such that $u$ has $\frac12$-H\"older direction on $[0,T)$ whenever $\Tstar(u_0)=T$ is real, and for every real $T$, the function $t\mapsto\norm{\omega(t)}_{L^\infty}$ is integrable on $[0,T]$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{periodicBKMIntegrability_of_direction} states: for every real $\nu$, if (D$_\nu$) and (R$_\nu$) hold when $\nu>0$, then the hypothesis \lean{PeriodicBKMIntegrability}~$\nu$ holds in the form stated in Section~\ref{sec:conditional}.
PAPER_QUOTE_END

Scope: this lock covers the claims listed in `TRUTH_GATE.lock` (`additional_locks`). It is not yet the
whole paper; the statements still outside every lock are listed there. (T_ν), (D_ν) and (R_ν) are
hypotheses, not results; (T_ν) and (R_ν) are open. Nothing here proves Statement (B), global
regularity, or any Clay problem.
-/

namespace TruthGatePaper6

open FeffermanClayNS NavierStokes3D PeriodicNSContinuation TruthGate TruthGatePaper TruthGatePaper4
  MeasureTheory

-- TRUTH-GATE LOCK BEGIN
/-! ### Paper-side notions (Mathlib only, plus the earlier locks' paper-side notions) -/

/-- Paper: (T_ν), the tether cubic rate for `‖ω‖_∞`. -/
def pTether (ν : ℝ) : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
    ∃ C κ : ℝ, 0 < κ ∧
      ∀ (T' : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), paperSolOn ν u₀ T' u p →
        ∀ t ∈ Set.Ico (0:ℝ) T', ∃ d : ℝ,
          HasDerivWithinAt (fun s => ⨆ x, ‖paperCurl (u s) x‖) d (Set.Ici t) t ∧
            d ≤ C * (⨆ x, ‖paperCurl (u t) x‖) ^ 2 - κ * (⨆ x, ‖paperCurl (u t) x‖) ^ 3

/-- Paper: `u` has `½`-Hölder direction on `[0, T)`. -/
def pHolderDir (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (T : ℝ) : Prop :=
  ∃ Ω K : ℝ, 0 < Ω ∧ ∀ t ∈ Set.Ico (0:ℝ) T, ∀ x y : EuclideanSpace ℝ (Fin 3),
    Ω ≤ ‖paperCurl (u t) x‖ → Ω ≤ ‖paperCurl (u t) y‖ →
      ‖‖paperCurl (u t) x‖⁻¹ • paperCurl (u t) x - ‖paperCurl (u t) y‖⁻¹ • paperCurl (u t) y‖ ≤
        K * Real.sqrt ‖x - y‖

/-- Paper: (D_ν). -/
def pDirCrit (ν : ℝ) : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
    ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
      ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) → ¬ pHolderDir u T

/-- Paper: (R_ν). -/
def pDirReg (ν : ℝ) : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
    ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
      ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) → pHolderDir u T

/-! ### The claims -/

/-- `periodicVorticityAPrioriBound_of_tetherCubicRate`. -/
def formal_claim_vortOfTether : Prop :=
  ∀ ν : ℝ, PeriodicTetherCubicRate ν → PeriodicVorticityAPrioriBound ν
/-- Paper: (T_ν) gives the vorticity bound up to any finite lifespan. -/
def paper_claim_vortOfTether : Prop :=
  ∀ ν : ℝ, (0 < ν → pTether ν) →
    (0 < ν → ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
      ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
        ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) →
          ∃ M : ℝ, ∀ t ∈ Set.Ico (0:ℝ) T, (⨆ x, ‖paperCurl (u t) x‖) ≤ M)

/-- `clay_B_exact_of_tetherCubicRate`. -/
def formal_claim_clayOfTether : Prop := ∀ ν : ℝ, PeriodicTetherCubicRate ν → Clay_B_exact ν
/-- Paper: (T_ν) gives Statement (B). -/
def paper_claim_clayOfTether : Prop :=
  ∀ ν : ℝ, (0 < ν → pTether ν) → (0 < ν → pStatementB ν)

/-- `integrability_of_directionCriterion`. -/
def formal_claim_dirInt : Prop :=
  ∀ ν : ℝ, 0 < ν → PeriodicDirectionCriterion ν →
    ∀ u₀ : VelocityField, IsPeriodicSmoothInitialData u₀ →
      ∀ (u : TimeDependentVelocity) (p : TimeDependentPressure), IsPeriodicMaximalSolution ν u₀ u p →
        (∀ T : ℝ, periodicTstar ν u₀ = (T : EReal) → VortDirHolderHalf u T) →
        ∀ T : ℝ, IntegrableOn (fun t => vorticity_sup_norm (vorticity (u t))) (Set.Icc 0 T)
/-- Paper: (D_ν) plus `½`-Hölder direction gives integrability on every `[0, T]`. -/
def paper_claim_dirInt : Prop :=
  ∀ ν : ℝ, 0 < ν → pDirCrit ν →
    ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
      ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
        (∀ T : ℝ, paperTstar ν u₀ = (T : EReal) → pHolderDir u T) →
        ∀ T : ℝ, MeasureTheory.IntegrableOn (fun t => ⨆ x, ‖paperCurl (u t) x‖) (Set.Icc 0 T)

/-- `periodicBKMIntegrability_of_direction`. -/
def formal_claim_bkmOfDir : Prop :=
  ∀ ν : ℝ, PeriodicDirectionCriterion ν → PeriodicDirectionRegularity ν → PeriodicBKMIntegrability ν
/-- Paper: (D_ν) and (R_ν) give the hypothesis `PeriodicBKMIntegrability`. -/
def paper_claim_bkmOfDir : Prop :=
  ∀ ν : ℝ, (0 < ν → pDirCrit ν) → (0 < ν → pDirReg ν) → paperBKMInt ν

/-! ### Bridges -/

theorem holder_iff (u : TimeDependentVelocity) (T : ℝ) : VortDirHolderHalf u T ↔ pHolderDir u T :=
  Iff.rfl

theorem tether_iff (ν : ℝ) : PeriodicTetherCubicRate ν ↔ (0 < ν → pTether ν) := by
  unfold PeriodicTetherCubicRate pTether
  constructor
  · intro h hν u₀ hd
    obtain ⟨C, κ, hκ, hr⟩ := h hν u₀ ((data_iff' u₀).2 hd)
    refine ⟨C, κ, hκ, fun T' u p hs => ?_⟩
    have h1 := hr u p T' ((TruthGate.solOn_iff ν u₀ T' u p).2 hs)
    simpa only [TruthGate.supNorm_eq] using h1
  · intro h hν u₀ hd
    obtain ⟨C, κ, hκ, hr⟩ := h hν u₀ ((data_iff' u₀).1 hd)
    refine ⟨C, κ, hκ, fun u p T' hs => ?_⟩
    have h1 := hr T' u p ((TruthGate.solOn_iff ν u₀ T' u p).1 hs)
    simpa only [TruthGate.supNorm_eq] using h1

theorem dirCrit_iff (ν : ℝ) : PeriodicDirectionCriterion ν ↔ (0 < ν → pDirCrit ν) := by
  unfold PeriodicDirectionCriterion pDirCrit
  constructor
  · intro h hν u₀ hd u p hm T hT
    exact h hν u₀ ((data_iff' u₀).2 hd) u p ((maximal_iff ν u₀ u p).2 hm) T
      (by rw [TruthGate.tstar_eq]; exact hT)
  · intro h hν u₀ hd u p hm T hT
    exact h hν u₀ ((data_iff' u₀).1 hd) u p ((maximal_iff ν u₀ u p).1 hm) T
      (by rw [← TruthGate.tstar_eq]; exact hT)

theorem dirReg_iff (ν : ℝ) : PeriodicDirectionRegularity ν ↔ (0 < ν → pDirReg ν) := by
  unfold PeriodicDirectionRegularity pDirReg
  constructor
  · intro h hν u₀ hd u p hm T hT
    exact h hν u₀ ((data_iff' u₀).2 hd) u p ((maximal_iff ν u₀ u p).2 hm) T
      (by rw [TruthGate.tstar_eq]; exact hT)
  · intro h hν u₀ hd u p hm T hT
    exact h hν u₀ ((data_iff' u₀).1 hd) u p ((maximal_iff ν u₀ u p).1 hm) T
      (by rw [← TruthGate.tstar_eq]; exact hT)

/-! ### Correspondences -/

theorem intended_correspondence_vortOfTether :
    formal_claim_vortOfTether ↔ paper_claim_vortOfTether := by
  constructor
  · intro h ν ht
    exact (apriori_iff ν).1 (h ν ((tether_iff ν).2 ht))
  · intro h ν ht
    exact (apriori_iff ν).2 (h ν ((tether_iff ν).1 ht))

theorem intended_correspondence_clayOfTether :
    formal_claim_clayOfTether ↔ paper_claim_clayOfTether := by
  constructor
  · intro h ν ht
    exact (clayB_iff ν).1 (h ν ((tether_iff ν).2 ht))
  · intro h ν ht
    exact (clayB_iff ν).2 (h ν ((tether_iff ν).1 ht))

theorem intended_correspondence_dirInt : formal_claim_dirInt ↔ paper_claim_dirInt := by
  constructor
  · intro h ν hν hD u₀ hd u p hm hdir T
    have h1 := h ν hν ((dirCrit_iff ν).2 fun _ => hD) u₀ ((data_iff' u₀).2 hd) u p
      ((maximal_iff ν u₀ u p).2 hm)
      (fun T hT => by rw [TruthGate.tstar_eq] at hT; exact hdir T hT) T
    simpa only [TruthGate.supNorm_eq] using h1
  · intro h ν hν hD u₀ hd u p hm hdir T
    have h1 := h ν hν ((dirCrit_iff ν).1 hD hν) u₀ ((data_iff' u₀).1 hd) u p
      ((maximal_iff ν u₀ u p).1 hm)
      (fun T hT => by rw [← TruthGate.tstar_eq] at hT; exact hdir T hT) T
    simpa only [TruthGate.supNorm_eq] using h1

theorem intended_correspondence_bkmOfDir : formal_claim_bkmOfDir ↔ paper_claim_bkmOfDir := by
  constructor
  · intro h ν hD hR
    exact (TruthGate.bkmInt_iff ν).1 (h ν ((dirCrit_iff ν).2 hD) ((dirReg_iff ν).2 hR))
  · intro h ν hD hR
    exact (TruthGate.bkmInt_iff ν).2 (h ν ((dirCrit_iff ν).1 hD) ((dirReg_iff ν).1 hR))
-- TRUTH-GATE LOCK END

theorem formal_claim_holds_vortOfTether : formal_claim_vortOfTether :=
  fun _ h => periodicVorticityAPrioriBound_of_tetherCubicRate h
theorem paper_claim_holds_vortOfTether : paper_claim_vortOfTether :=
  intended_correspondence_vortOfTether.mp formal_claim_holds_vortOfTether

theorem formal_claim_holds_clayOfTether : formal_claim_clayOfTether :=
  fun ν h => clay_B_exact_of_tetherCubicRate ν h
theorem paper_claim_holds_clayOfTether : paper_claim_clayOfTether :=
  intended_correspondence_clayOfTether.mp formal_claim_holds_clayOfTether

theorem formal_claim_holds_dirInt : formal_claim_dirInt :=
  fun _ hν hD _ hu₀ _ _ hm hdir T => integrability_of_directionCriterion hν hD hu₀ hm hdir T
theorem paper_claim_holds_dirInt : paper_claim_dirInt :=
  intended_correspondence_dirInt.mp formal_claim_holds_dirInt

theorem formal_claim_holds_bkmOfDir : formal_claim_bkmOfDir :=
  fun _ hD hR => periodicBKMIntegrability_of_direction hD hR
theorem paper_claim_holds_bkmOfDir : paper_claim_bkmOfDir :=
  intended_correspondence_bkmOfDir.mp formal_claim_holds_bkmOfDir

end TruthGatePaper6
