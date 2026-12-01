/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import PeriodicNSContinuation.SemanticsPaper
import PeriodicNSContinuation.IntegrabilityAttack

/-!
# Truth Gate: additional lock "paper-statements-4" (see `TRUTH_GATE.md`)

PAPER_PATH: paper/periodic-ns-classical-continuation.tex
PAPER_SHA256: 2f5b0a8f4ac6346420eb2dbdacc8ab866a8486f52d33ab84a27f818508a215b4
PAPER_SECTION: Section "Further reductions of the open hypothesis (work in progress)", Routes 1 and 2

Each claim `X` has `formal_claim_X` (the statement of the repository theorem),
`paper_claim_X` (an independent transcription of the quoted paper sentence, using only Mathlib and
the paper-side notions of the main lock and of the lock "paper-statements"), and
`intended_correspondence_X : formal_claim_X ↔ paper_claim_X`.

The quoted sentences (verbatim from the paper):

PAPER_QUOTE_BEGIN
\item \lean{integrability_of_smallDataGlobal}, from \lean{PeriodicSmallDataGlobal}~\cite{FujitaKato1964}. Precisely, \lean{integrability_of_smallDataGlobal} states: for every $\nu>0$, every real $\varepsilon$ and every function $N$ from fields to $\mathbb{R}$, if $\Tstar(u_0)=\infty$ for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$ with $N(u_0)<\varepsilon$, then for every such $u_0$ with $N(u_0)<\varepsilon$, every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, and every real $T$, the function $t\mapsto\norm{\omega(t)}_{L^\infty}$ is integrable on $[0,T]$;
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\item \lean{integrability_of_prodiSerrin}, from \lean{PeriodicProdiSerrinCriterion}~\cite{Prodi1959,Serrin1963} (endpoint $L^\infty_tL^\infty_x$) plus a velocity bound. Precisely, with $\norm{u(t)}_{L^\infty}=\sup_x\abs{u(t)(x)}$ (the real supremum \lean{iSup}), \lean{integrability_of_prodiSerrin} states: for every $\nu>0$, if for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$, every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, and every real $T$ with $\Tstar(u_0)=T$ there is no real $M$ with $\norm{u(t)}_{L^\infty}\le M$ for all $t\in[0,T)$, then for every such $u_0$ and $(u,p)$ for which, whenever $\Tstar(u_0)=T$ is real, some real $M$ has $\norm{u(t)}_{L^\infty}\le M$ for all $t\in[0,T)$, and for every real $T$, the function $t\mapsto\norm{\omega(t)}_{L^\infty}$ is integrable on $[0,T]$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\item Route 1 (the $\kappa=0$ analogue of the tether), \lean{periodicBKMIntegrability_of_vorticityAPriori} (proved): from the \textbf{open} \lean{PeriodicVorticityAPrioriBound}. Precisely, it states: for every real $\nu$, if, when $\nu>0$, for every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$, every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$ for every real $T'$ with $0<T'<\Tstar(u_0)$, and every real $T$ with $\Tstar(u_0)=T$ some real $M$ has $\norm{\omega(t)}_{L^\infty}\le M$ for all $t\in[0,T)$, then the hypothesis \lean{PeriodicBKMIntegrability}~$\nu$ holds in the form stated in Section~\ref{sec:conditional}.
PAPER_QUOTE_END

Scope: this lock covers the claims listed in `TRUTH_GATE.lock` (`additional_locks`). It is not yet the
whole paper; the statements still outside every lock are listed there. The hypotheses of these
three theorems (small-data global existence, the Prodi–Serrin criterion, the vorticity a-priori
bound) are assumptions, not results. Nothing here proves Statement (B), global regularity, or any
Clay problem.
-/

namespace TruthGatePaper4

open FeffermanClayNS NavierStokes3D PeriodicNSContinuation TruthGate TruthGatePaper MeasureTheory

-- TRUTH-GATE LOCK BEGIN
/-! ### The claims -/

/-- `integrability_of_smallDataGlobal`. -/
def formal_claim_smallData : Prop :=
  ∀ (ν ε : ℝ) (N : VelocityField → ℝ), 0 < ν → PeriodicSmallDataGlobal ν N ε →
    ∀ u₀ : VelocityField, IsPeriodicSmoothInitialData u₀ → N u₀ < ε →
      ∀ (u : TimeDependentVelocity) (p : TimeDependentPressure), IsPeriodicMaximalSolution ν u₀ u p →
        ∀ T : ℝ, IntegrableOn (fun t => vorticity_sup_norm (vorticity (u t))) (Set.Icc 0 T)
/-- Paper: small-data global existence gives integrability on every `[0, T]`. -/
def paper_claim_smallData : Prop :=
  ∀ (ν ε : ℝ) (N : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) → ℝ), 0 < ν →
    (∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ → N u₀ < ε →
      paperTstar ν u₀ = ⊤) →
    ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ → N u₀ < ε →
      ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
        ∀ T : ℝ, MeasureTheory.IntegrableOn (fun t => ⨆ x, ‖paperCurl (u t) x‖) (Set.Icc 0 T)

/-- `integrability_of_prodiSerrin`. -/
def formal_claim_prodiSerrin : Prop :=
  ∀ ν : ℝ, 0 < ν → PeriodicProdiSerrinCriterion ν →
    ∀ u₀ : VelocityField, IsPeriodicSmoothInitialData u₀ →
      ∀ (u : TimeDependentVelocity) (p : TimeDependentPressure), IsPeriodicMaximalSolution ν u₀ u p →
        (∀ T : ℝ, periodicTstar ν u₀ = (T : EReal) →
          ∃ M : ℝ, ∀ t ∈ Set.Ico (0:ℝ) T, velSupNorm (u t) ≤ M) →
        ∀ T : ℝ, IntegrableOn (fun t => vorticity_sup_norm (vorticity (u t))) (Set.Icc 0 T)
/-- Paper: the Prodi–Serrin criterion plus a velocity bound gives integrability on every `[0, T]`. -/
def paper_claim_prodiSerrin : Prop :=
  ∀ ν : ℝ, 0 < ν →
    (∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
      ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
        ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) →
          ¬ ∃ M : ℝ, ∀ t ∈ Set.Ico (0:ℝ) T, (⨆ x, ‖u t x‖) ≤ M) →
    ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
      ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
        (∀ T : ℝ, paperTstar ν u₀ = (T : EReal) →
          ∃ M : ℝ, ∀ t ∈ Set.Ico (0:ℝ) T, (⨆ x, ‖u t x‖) ≤ M) →
        ∀ T : ℝ, MeasureTheory.IntegrableOn (fun t => ⨆ x, ‖paperCurl (u t) x‖) (Set.Icc 0 T)

/-- `periodicBKMIntegrability_of_vorticityAPriori`. -/
def formal_claim_vortAPriori : Prop :=
  ∀ ν : ℝ, PeriodicVorticityAPrioriBound ν → PeriodicBKMIntegrability ν
/-- Paper: the vorticity a-priori bound gives the hypothesis `PeriodicBKMIntegrability`. -/
def paper_claim_vortAPriori : Prop :=
  ∀ ν : ℝ,
    (0 < ν → ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
      ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), pMaximal ν u₀ u p →
        ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) →
          ∃ M : ℝ, ∀ t ∈ Set.Ico (0:ℝ) T, (⨆ x, ‖paperCurl (u t) x‖) ≤ M) →
    paperBKMInt ν

/-! ### Bridges -/

theorem small_iff (ν ε : ℝ) (N : VelocityField → ℝ) (hν : 0 < ν) :
    PeriodicSmallDataGlobal ν N ε ↔
      (∀ u₀ : VelocityField, pDatum u₀ → N u₀ < ε → paperTstar ν u₀ = ⊤) := by
  unfold PeriodicSmallDataGlobal
  constructor
  · intro h u₀ hd hN
    rw [← TruthGate.tstar_eq]
    exact h hν u₀ ((data_iff' u₀).2 hd) hN
  · intro h _ u₀ hd hN
    rw [TruthGate.tstar_eq]
    exact h u₀ ((data_iff' u₀).1 hd) hN

theorem ps_iff (ν : ℝ) (hν : 0 < ν) :
    PeriodicProdiSerrinCriterion ν ↔
      (∀ u₀ : VelocityField, pDatum u₀ →
        ∀ (u : TimeDependentVelocity) (p : TimeDependentPressure), pMaximal ν u₀ u p →
          ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) →
            ¬ ∃ M : ℝ, ∀ t ∈ Set.Ico (0:ℝ) T, (⨆ x, ‖u t x‖) ≤ M) := by
  unfold PeriodicProdiSerrinCriterion velSupNorm
  constructor
  · intro h u₀ hd u p hm T hT
    exact h hν u₀ ((data_iff' u₀).2 hd) u p ((maximal_iff ν u₀ u p).2 hm) T
      (by rw [TruthGate.tstar_eq]; exact hT)
  · intro h _ u₀ hd u p hm T hT
    exact h u₀ ((data_iff' u₀).1 hd) u p ((maximal_iff ν u₀ u p).1 hm) T
      (by rw [← TruthGate.tstar_eq]; exact hT)

theorem apriori_iff (ν : ℝ) :
    PeriodicVorticityAPrioriBound ν ↔
      (0 < ν → ∀ u₀ : VelocityField, pDatum u₀ →
        ∀ (u : TimeDependentVelocity) (p : TimeDependentPressure), pMaximal ν u₀ u p →
          ∀ T : ℝ, paperTstar ν u₀ = (T : EReal) →
            ∃ M : ℝ, ∀ t ∈ Set.Ico (0:ℝ) T, (⨆ x, ‖paperCurl (u t) x‖) ≤ M) := by
  unfold PeriodicVorticityAPrioriBound
  constructor
  · intro h hν u₀ hd u p hm T hT
    have := h hν u₀ ((data_iff' u₀).2 hd) u p ((maximal_iff ν u₀ u p).2 hm) T
      (by rw [TruthGate.tstar_eq]; exact hT)
    simpa only [TruthGate.supNorm_eq] using this
  · intro h hν u₀ hd u p hm T hT
    have := h hν u₀ ((data_iff' u₀).1 hd) u p ((maximal_iff ν u₀ u p).1 hm) T
      (by rw [← TruthGate.tstar_eq]; exact hT)
    simpa only [TruthGate.supNorm_eq] using this

/-! ### Correspondences -/

theorem intended_correspondence_smallData : formal_claim_smallData ↔ paper_claim_smallData := by
  constructor
  · intro h ν ε N hν hs u₀ hd hN u p hm T
    have := h ν ε N hν ((small_iff ν ε N hν).2 hs) u₀ ((data_iff' u₀).2 hd) hN u p
      ((maximal_iff ν u₀ u p).2 hm) T
    simpa only [TruthGate.supNorm_eq] using this
  · intro h ν ε N hν hs u₀ hd hN u p hm T
    have := h ν ε N hν ((small_iff ν ε N hν).1 hs) u₀ ((data_iff' u₀).1 hd) hN u p
      ((maximal_iff ν u₀ u p).1 hm) T
    simpa only [TruthGate.supNorm_eq] using this

theorem intended_correspondence_prodiSerrin :
    formal_claim_prodiSerrin ↔ paper_claim_prodiSerrin := by
  constructor
  · intro h ν hν hps u₀ hd u p hm hb T
    have := h ν hν ((ps_iff ν hν).2 hps) u₀ ((data_iff' u₀).2 hd) u p
      ((maximal_iff ν u₀ u p).2 hm)
      (fun T hT => by rw [TruthGate.tstar_eq] at hT; exact hb T hT) T
    simpa only [TruthGate.supNorm_eq] using this
  · intro h ν hν hps u₀ hd u p hm hb T
    have := h ν hν ((ps_iff ν hν).1 hps) u₀ ((data_iff' u₀).1 hd) u p
      ((maximal_iff ν u₀ u p).1 hm)
      (fun T hT => by rw [← TruthGate.tstar_eq] at hT; exact hb T hT) T
    simpa only [TruthGate.supNorm_eq] using this

theorem intended_correspondence_vortAPriori :
    formal_claim_vortAPriori ↔ paper_claim_vortAPriori := by
  constructor
  · intro h ν ha
    exact (TruthGate.bkmInt_iff ν).1 (h ν ((apriori_iff ν).2 ha))
  · intro h ν ha
    exact (TruthGate.bkmInt_iff ν).2 (h ν ((apriori_iff ν).1 ha))
-- TRUTH-GATE LOCK END

theorem formal_claim_holds_smallData : formal_claim_smallData :=
  fun _ _ _ hν h _ hu₀ hN _ _ hm T => integrability_of_smallDataGlobal hν h hu₀ hN hm T
theorem paper_claim_holds_smallData : paper_claim_smallData :=
  intended_correspondence_smallData.mp formal_claim_holds_smallData

theorem formal_claim_holds_prodiSerrin : formal_claim_prodiSerrin :=
  fun _ hν hPS _ hu₀ _ _ hm hb T => integrability_of_prodiSerrin hν hPS hu₀ hm hb T
theorem paper_claim_holds_prodiSerrin : paper_claim_prodiSerrin :=
  intended_correspondence_prodiSerrin.mp formal_claim_holds_prodiSerrin

theorem formal_claim_holds_vortAPriori : formal_claim_vortAPriori :=
  fun _ h => periodicBKMIntegrability_of_vorticityAPriori h
theorem paper_claim_holds_vortAPriori : paper_claim_vortAPriori :=
  intended_correspondence_vortAPriori.mp formal_claim_holds_vortAPriori

end TruthGatePaper4
