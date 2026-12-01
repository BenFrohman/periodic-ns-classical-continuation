/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import PeriodicNSContinuation.SemanticsPaper5
import PeriodicNSContinuation.SemanticsPaper6
import PeriodicNSContinuation.DirectionCriterion
import PeriodicNSContinuation.TetherKappaZero

/-!
# Truth Gate: additional lock "paper-statements-7" (see `TRUTH_GATE.md`)

PAPER_PATH: paper/periodic-ns-classical-continuation.tex
PAPER_SHA256: 2f5b0a8f4ac6346420eb2dbdacc8ab866a8486f52d33ab84a27f818508a215b4
PAPER_SECTION: Section "Further reductions of the open hypothesis (work in progress)", direction
growth and the `κ = 0` tether

Each claim `X` has `formal_claim_X` (the statement of the repository theorem),
`paper_claim_X` (an independent transcription of the quoted paper sentence, using only Mathlib,
the paper-side notions of the earlier locks, and the paper-side notions `pGrowth` (G_ν),
`pTetherCtrl` and `pTD` (TD_{κ,ν}) defined below), and
`intended_correspondence_X : formal_claim_X ↔ paper_claim_X`.

The quoted sentences (verbatim from the paper):

PAPER_QUOTE_BEGIN
Precisely, for $\nu>0$ let (G$_\nu$) be the statement: for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$, every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, and every real $T$ with $\Tstar(u_0)=T$ such that $u$ has $\frac12$-H\"older direction on $[0,T)$, some real $A$ has $\sum_{k,i}(1+\abs{k}^2)\,2\operatorname{Re}\bigl(\overline{\widehat{u(t)}_{k,i}}\,F_\nu(\widehat{u(t)})_{k,i}\bigr)\le A\norm{u(t)}_{H^1}^2$ for all $t\in(0,T)$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
With (L$_\nu$), (D$_\nu$) and (R$_\nu$) as above, \lean{periodicDirectionCriterion_of_growth} states: for every real $\nu$, if (G$_\nu$) and (L$_\nu$) hold when $\nu>0$, then (D$_\nu$) holds when $\nu>0$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{periodicBKMIntegrability_of_directionGrowth} states: for every real $\nu$, if (G$_\nu$), (L$_\nu$) and (R$_\nu$) hold when $\nu>0$, then the hypothesis \lean{PeriodicBKMIntegrability}~$\nu$ holds in the form stated in Section~\ref{sec:conditional}.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
Precisely, for real $\kappa$ say that $u$ has \emph{tether control of strength $\kappa$ on $[0,T)$} if $-\kappa\int_{[0,1]^3}\abs{\omega(t)(x)}^2\abs{g(x)}^2\dd x\le0$ for every $t\in[0,T)$ and every $g\colon\mathbb{R}^3\to\mathbb{R}^3$ (the Bochner integral, which is $0$ for a non-integrable function), and for $\nu>0$ let (TD$_{\kappa,\nu}$) be the statement: for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$, every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, and every real $T$ with $\Tstar(u_0)=T$, if $u$ has tether control of strength $\kappa$ on $[0,T)$, then $u$ has $\frac12$-H\"older direction on $[0,T)$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{tetherImpliesDirection_zero_iff} states: for every real $\nu$, (TD$_{0,\nu}$) holds when $\nu>0$ if and only if (R$_\nu$) holds when $\nu>0$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{periodicBKMIntegrability_of_tetherKappaZero} states: for every real $\nu$, if (D$_\nu$) and (TD$_{0,\nu}$) hold when $\nu>0$, then the hypothesis \lean{PeriodicBKMIntegrability}~$\nu$ holds in the form stated in Section~\ref{sec:conditional}.
PAPER_QUOTE_END

Scope: this lock covers the claims listed in `TRUTH_GATE.lock` (`additional_locks`). It is not yet the
whole paper; the statements still outside every lock are listed there. (G_ν), (L_ν), (D_ν), (R_ν)
and (TD_{0,ν}) are hypotheses, not results; (R_ν) is open. Nothing here proves Statement (B),
global regularity, or any Clay problem.
-/

namespace TruthGatePaper7

open FeffermanClayNS NavierStokes3D PeriodicNSContinuation TorusFourierNS TruthGate TruthGatePaper
  TruthGatePaper2 TruthGatePaper3 TruthGatePaper5 TruthGatePaper6 MeasureTheory

-- TRUTH-GATE LOCK BEGIN
/-! ### Paper-side notions (Mathlib only, plus the earlier locks' paper-side notions) -/

/-- Paper: (G_ν), the constant-rate enstrophy growth under `½`-Hölder direction. -/
def pGrowth (ν : ℝ) : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
    ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
      ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) → pHolderDir u T →
        ∃ A : ℝ, ∀ t ∈ Set.Ioo (0:ℝ) T,
          ∑' q : (Fin 3 → ℤ) × Fin 3, (1 + ∑ j : Fin 3, ((q.1 j : ℝ)) ^ 2) *
              (2 * ((starRingEnd ℂ) (pFC (u t) q.1 q.2) * pNS ν (pFC (u t)) q.1 q.2).re) ≤
            A * pHsNorm 1 (u t) ^ 2

/-- Paper: `u` has tether control of strength `κ` on `[0, T)`. -/
def pTetherCtrl (κ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    Prop :=
  ∀ t ∈ Set.Ico (0:ℝ) T, ∀ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    -κ * pCube (fun x => ‖paperCurl (u t) x‖ ^ 2 * ‖g x‖ ^ 2) ≤ 0

/-- Paper: (TD_{κ,ν}). -/
def pTD (κ ν : ℝ) : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
    ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
      ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) → pTetherCtrl κ u T → pHolderDir u T

/-! ### The claims -/

/-- `periodicDirectionCriterion_of_growth`. -/
def formal_claim_dirCritOfGrowth : Prop :=
  ∀ ν : ℝ, PeriodicDirectionEnstrophyGrowth ν → PeriodicH1BlowupCriterion ν →
    PeriodicDirectionCriterion ν
/-- Paper: (G_ν) and (L_ν) give (D_ν). -/
def paper_claim_dirCritOfGrowth : Prop :=
  ∀ ν : ℝ, (0 < ν → pGrowth ν) → (0 < ν → pH1Blowup ν) → (0 < ν → pDirCrit ν)

/-- `periodicBKMIntegrability_of_directionGrowth`. -/
def formal_claim_bkmOfDirGrowth : Prop :=
  ∀ ν : ℝ, PeriodicDirectionEnstrophyGrowth ν → PeriodicH1BlowupCriterion ν →
    PeriodicDirectionRegularity ν → PeriodicBKMIntegrability ν
/-- Paper: (G_ν), (L_ν) and (R_ν) give the hypothesis `PeriodicBKMIntegrability`. -/
def paper_claim_bkmOfDirGrowth : Prop :=
  ∀ ν : ℝ, (0 < ν → pGrowth ν) → (0 < ν → pH1Blowup ν) → (0 < ν → pDirReg ν) → paperBKMInt ν

/-- `tetherImpliesDirection_zero_iff`. -/
def formal_claim_tdZeroIff : Prop :=
  ∀ ν : ℝ, (PeriodicTetherImpliesDirection 0 ν ↔ PeriodicDirectionRegularity ν)
/-- Paper: (TD_{0,ν}) is equivalent to (R_ν). -/
def paper_claim_tdZeroIff : Prop :=
  ∀ ν : ℝ, ((0 < ν → pTD 0 ν) ↔ (0 < ν → pDirReg ν))

/-- `periodicBKMIntegrability_of_tetherKappaZero`. -/
def formal_claim_bkmOfTetherZero : Prop :=
  ∀ ν : ℝ, PeriodicDirectionCriterion ν → PeriodicTetherImpliesDirection 0 ν →
    PeriodicBKMIntegrability ν
/-- Paper: (D_ν) and (TD_{0,ν}) give the hypothesis `PeriodicBKMIntegrability`. -/
def paper_claim_bkmOfTetherZero : Prop :=
  ∀ ν : ℝ, (0 < ν → pDirCrit ν) → (0 < ν → pTD 0 ν) → paperBKMInt ν

/-! ### Bridges -/

theorem blowup_iff' (ν : ℝ) : PeriodicH1BlowupCriterion ν ↔ (0 < ν → pH1Blowup ν) := by
  constructor
  · intro h hν
    exact (blowup_iff ν hν).1 h
  · intro h
    by_cases hν : 0 < ν
    · exact (blowup_iff ν hν).2 (h hν)
    · intro hν'
      exact absurd hν' hν

theorem growth_iff (ν : ℝ) : PeriodicDirectionEnstrophyGrowth ν ↔ (0 < ν → pGrowth ν) := by
  unfold PeriodicDirectionEnstrophyGrowth pGrowth
  constructor
  · intro h hν u₀ hd u p hm T hT hdir
    have h1 := h hν u₀ ((data_iff' u₀).2 hd) u p ((maximal_iff ν u₀ u p).2 hm) T
      (by rw [TruthGate.tstar_eq]; exact hT) ((holder_iff u T).2 hdir)
    simp only [ns_eq, fc_eq, rateOf_eq, pRate, pW_one, h1Sq_eq] at h1
    exact h1
  · intro h hν u₀ hd u p hm T hT hdir
    have h1 := h hν u₀ ((data_iff' u₀).1 hd) u p ((maximal_iff ν u₀ u p).1 hm) T
      (by rw [← TruthGate.tstar_eq]; exact hT) ((holder_iff u T).1 hdir)
    simp only [ns_eq, fc_eq, rateOf_eq, pRate, pW_one, h1Sq_eq]
    exact h1

theorem ctrl_iff (κ : ℝ) (u : TimeDependentVelocity) (T : ℝ) :
    TetherGeometricControl κ u T ↔ pTetherCtrl κ u T :=
  Iff.rfl

theorem td_iff (κ ν : ℝ) : PeriodicTetherImpliesDirection κ ν ↔ (0 < ν → pTD κ ν) := by
  unfold PeriodicTetherImpliesDirection pTD
  constructor
  · intro h hν u₀ hd u p hm T hT hc
    exact h hν u₀ ((data_iff' u₀).2 hd) u p ((maximal_iff ν u₀ u p).2 hm) T
      (by rw [TruthGate.tstar_eq]; exact hT) hc
  · intro h hν u₀ hd u p hm T hT hc
    exact h hν u₀ ((data_iff' u₀).1 hd) u p ((maximal_iff ν u₀ u p).1 hm) T
      (by rw [← TruthGate.tstar_eq]; exact hT) hc

/-! ### Correspondences -/

theorem intended_correspondence_dirCritOfGrowth :
    formal_claim_dirCritOfGrowth ↔ paper_claim_dirCritOfGrowth := by
  constructor
  · intro h ν hG hL
    exact (dirCrit_iff ν).1 (h ν ((growth_iff ν).2 hG) ((blowup_iff' ν).2 hL))
  · intro h ν hG hL
    exact (dirCrit_iff ν).2 (h ν ((growth_iff ν).1 hG) ((blowup_iff' ν).1 hL))

theorem intended_correspondence_bkmOfDirGrowth :
    formal_claim_bkmOfDirGrowth ↔ paper_claim_bkmOfDirGrowth := by
  constructor
  · intro h ν hG hL hR
    exact (TruthGate.bkmInt_iff ν).1
      (h ν ((growth_iff ν).2 hG) ((blowup_iff' ν).2 hL) ((dirReg_iff ν).2 hR))
  · intro h ν hG hL hR
    exact (TruthGate.bkmInt_iff ν).2
      (h ν ((growth_iff ν).1 hG) ((blowup_iff' ν).1 hL) ((dirReg_iff ν).1 hR))

theorem intended_correspondence_tdZeroIff :
    formal_claim_tdZeroIff ↔ paper_claim_tdZeroIff := by
  constructor
  · intro h ν
    rw [← td_iff, ← dirReg_iff]
    exact h ν
  · intro h ν
    rw [td_iff, dirReg_iff]
    exact h ν

theorem intended_correspondence_bkmOfTetherZero :
    formal_claim_bkmOfTetherZero ↔ paper_claim_bkmOfTetherZero := by
  constructor
  · intro h ν hD hT
    exact (TruthGate.bkmInt_iff ν).1 (h ν ((dirCrit_iff ν).2 hD) ((td_iff 0 ν).2 hT))
  · intro h ν hD hT
    exact (TruthGate.bkmInt_iff ν).2 (h ν ((dirCrit_iff ν).1 hD) ((td_iff 0 ν).1 hT))
-- TRUTH-GATE LOCK END

theorem formal_claim_holds_dirCritOfGrowth : formal_claim_dirCritOfGrowth :=
  fun _ hG hL => periodicDirectionCriterion_of_growth hG hL
theorem paper_claim_holds_dirCritOfGrowth : paper_claim_dirCritOfGrowth :=
  intended_correspondence_dirCritOfGrowth.mp formal_claim_holds_dirCritOfGrowth

theorem formal_claim_holds_bkmOfDirGrowth : formal_claim_bkmOfDirGrowth :=
  fun _ hG hL hR => periodicBKMIntegrability_of_directionGrowth hG hL hR
theorem paper_claim_holds_bkmOfDirGrowth : paper_claim_bkmOfDirGrowth :=
  intended_correspondence_bkmOfDirGrowth.mp formal_claim_holds_bkmOfDirGrowth

theorem formal_claim_holds_tdZeroIff : formal_claim_tdZeroIff :=
  fun ν => tetherImpliesDirection_zero_iff ν
theorem paper_claim_holds_tdZeroIff : paper_claim_tdZeroIff :=
  intended_correspondence_tdZeroIff.mp formal_claim_holds_tdZeroIff

theorem formal_claim_holds_bkmOfTetherZero : formal_claim_bkmOfTetherZero :=
  fun _ hD h => periodicBKMIntegrability_of_tetherKappaZero hD h
theorem paper_claim_holds_bkmOfTetherZero : paper_claim_bkmOfTetherZero :=
  intended_correspondence_bkmOfTetherZero.mp formal_claim_holds_bkmOfTetherZero

end TruthGatePaper7
