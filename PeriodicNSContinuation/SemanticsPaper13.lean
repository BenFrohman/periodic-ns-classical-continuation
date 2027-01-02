/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import PeriodicNSContinuation.SemanticsPaper10
import PeriodicNSContinuation.UnconditionalRelease

/-!
# Truth Gate: additional lock "paper-statements-13" (see `TRUTH_GATE.md`)

PAPER_PATH: paper/periodic-ns-classical-continuation.tex
PAPER_SHA256: f10b463466b4cd56a3f470488912b4915881e462ee4e533b9c85b058f9461ff0
PAPER_SECTION: Section "Proved results (no hypothesis Props)", Theorem "Unconditional forms of
three intermediate statements" (Theorem 5.8), which describes the three theorems of
`UnconditionalRelease.lean` added at commit c717154

Each claim `X` has `formal_claim_X` (the statement of the repository theorem), `paper_claim_X`
(an independent transcription of the quoted paper sentence, using only Mathlib, the paper-side
notions of the earlier locks `paperSolOn`, `paperCurl`, `pDatum`, `pFC`, `pHsNorm`, `pLeray`, and
the paper-side notions `pBox`, `pExt`, `pGal`, `pGalSol` defined below), and
`intended_correspondence_X : formal_claim_X ↔ paper_claim_X`.

The quoted sentences (verbatim from the paper):

PAPER_QUOTE_BEGIN
Write $\norm{v}_{L^2}=\norm{v}_{H^0}$. \lean{energy_hasDerivAt_unconditional}\coined{} states: for every $\nu>0$, every field $u_0$, every real $T'$, every pair $(u,p)$ that is a smooth periodic solution on $[0,T']$ with data $u_0$, and every $t\in(0,T')$, the function $s\mapsto\norm{u(s)}_{L^2}^2$ has derivative $-8\pi^2\nu\bigl(\norm{u(t)}_{H^1}^2-\norm{u(t)}_{L^2}^2\bigr)$ at $t$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
For a natural number $N$ let $\mathcal B_N=\{k\in\mathbb{Z}^3:\abs{k_j}\le N\text{ for every }j\}$. A \emph{Galerkin state of order $N$} is a family of coefficients $\beta_{k,i}\in\mathbb{C}$, indexed by $k\in\mathcal B_N$ and $i\in\{1,2,3\}$; its \emph{extension by zero} $\tilde\beta$ is the Fourier field with $\tilde\beta_{k,i}=\beta_{k,i}$ for $k\in\mathcal B_N$ and $\tilde\beta_{k,i}=0$ otherwise. For $k\in\mathcal B_N$ and $i\in\{1,2,3\}$ the \emph{Galerkin Navier--Stokes field} is $(G_{N,\nu}(\beta))_{k,i}=-4\pi^2\nu\abs{k}^2\beta_{k,i}-\bigl(P_k\bigl(2\pi i\sum_{m\in\mathcal B_N}(\tilde\beta_m\cdot(k-m))\,\tilde\beta_{k-m}\bigr)\bigr)_i$, with $P_k$ as in the notation above. A map $\alpha$ from $\mathbb{R}$ to Galerkin states of order $N$ is a \emph{Galerkin solution of order $N$ for $\nu$ on $[0,T]$ with data $u_0$} if $\alpha(0)_{k,i}=\widehat{u_0}_{k,i}$ for every $k\in\mathcal B_N$ and every $i$, and for every $\tau\in[0,T]$ and every $k\in\mathcal B_N$ and $i$, the function $\tau'\mapsto\alpha(\tau')_{k,i}$ has derivative $(G_{N,\nu}(\alpha(\tau)))_{k,i}$ at $\tau$. \lean{galerkinStructurePreserved}\coined{} states: for every real $\nu$, every smooth, divergence-free, $\mathbb{Z}^3$-periodic $u_0$, every natural number $N$, every real $T$, every map $\alpha$ that is a Galerkin solution of order $N$ for $\nu$ on $[0,T]$ with data $u_0$, and every $t\in[0,T]$, the extension by zero of $\alpha(t)$ is Hermitian, $\widetilde{\alpha(t)}_{-k,i}=\overline{\widetilde{\alpha(t)}_{k,i}}$ for every $k\in\mathbb{Z}^3$ and every $i$, and divergence-free, $\sum_i k_i\,\widetilde{\alpha(t)}_{k,i}=0$ for every $k\in\mathbb{Z}^3$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
Let $\norm{\nabla v}_{L^\infty}=\sup_x\norm{Dv(x)}$ (operator norm) and $\norm{\omega}_{L^\infty}=\sup_x\abs{(\nabla\times v)(x)}$ (real suprema, as above). \lean{periodicLogSobolevBKMBound}\coined{} states: for every real $s>5/2$ there is a real $K\ge0$ such that every smooth, divergence-free, $\mathbb{Z}^3$-periodic $v$ satisfies $\norm{\nabla v}_{L^\infty}\le K\bigl(1+\norm{\omega}_{L^\infty}\bigl(1+\log(1+\norm{v}_{H^s}^2)\bigr)\bigr)$.
PAPER_QUOTE_END

Scope: this lock covers the three theorems of `UnconditionalRelease.lean` as the paper states them.
Statement (B) (`clay_B_exact_of_integrability`) remains conditional on the open
`PeriodicBKMIntegrability`; nothing here proves Statement (B), global regularity, or any Clay
problem.
-/

namespace TruthGatePaper13

open FeffermanClayNS NavierStokes3D PeriodicNSContinuation TorusFourierNS TruthGate TruthGatePaper
  TruthGatePaper2

-- TRUTH-GATE LOCK BEGIN
/-! ### Paper-side notions (Mathlib only, plus the earlier locks' paper-side notions) -/

/-- Paper: the mode box `B_N = {k ∈ ℤ³ : |kⱼ| ≤ N for every j}`. -/
noncomputable def pBox (N : ℕ) : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

/-- Paper: the extension by zero `β̃` of a Galerkin state of order `N`. -/
noncomputable def pExt (N : ℕ) (β : pBox N → Fin 3 → ℂ) : (Fin 3 → ℤ) → Fin 3 → ℂ :=
  fun k i => if h : k ∈ pBox N then β ⟨k, h⟩ i else 0

/-- Paper: the Galerkin Navier--Stokes field `G_{N,ν}`. -/
noncomputable def pGal (N : ℕ) (ν : ℝ) (β : pBox N → Fin 3 → ℂ) : pBox N → Fin 3 → ℂ :=
  fun k i =>
    -((4 * Real.pi ^ 2 * ν * ∑ j : Fin 3, ((k.1 j : ℝ)) ^ 2 : ℝ) : ℂ) * β k i -
      pLeray k.1 (fun j => 2 * Real.pi * Complex.I * ∑ m : pBox N,
        (∑ l : Fin 3, pExt N β m.1 l * (((k.1 - m.1) l : ℤ) : ℂ)) * pExt N β (k.1 - m.1) j) i

/-- Paper: `α` is a Galerkin solution of order `N` for `ν` on `[0, T]` with data `u₀`. -/
def pGalSol (N : ℕ) (ν : ℝ) (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (T : ℝ)
    (α : ℝ → pBox N → Fin 3 → ℂ) : Prop :=
  (∀ (k : pBox N) (i : Fin 3), α 0 k i = pFC u₀ k.1 i) ∧
    ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ (k : pBox N) (i : Fin 3),
      HasDerivAt (fun τ' => α τ' k i) (pGal N ν (α τ) k i) τ

/-! ### The claims -/

/-- `energy_hasDerivAt_unconditional`. -/
def formal_claim_energyUncond : Prop :=
  ∀ ν : ℝ, 0 < ν →
    ∀ (u₀ : VelocityField) (u : TimeDependentVelocity) (p : TimeDependentPressure) (T' : ℝ),
      IsPeriodicSmoothSolutionOn ν u₀ (fun _ _ => 0) T' u p → ∀ t ∈ Set.Ioo (0 : ℝ) T',
        HasDerivAt (fun t => hsSq 0 (u t)) (-(8 * Real.pi ^ 2 * ν) * (h1Sq (u t) - hsSq 0 (u t))) t
/-- Paper: the energy equality on a solution interval, with no hypothesis. -/
def paper_claim_energyUncond : Prop :=
  ∀ ν : ℝ, 0 < ν →
    ∀ (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (T' : ℝ)
      (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ), paperSolOn ν u₀ T' u p →
      ∀ t ∈ Set.Ioo (0 : ℝ) T',
        HasDerivAt (fun s => pHsNorm 0 (u s) ^ 2)
          (-(8 * Real.pi ^ 2 * ν) * (pHsNorm 1 (u t) ^ 2 - pHsNorm 0 (u t) ^ 2)) t

/-- `galerkinStructurePreserved`. -/
def formal_claim_galerkinStruct : Prop := ∀ ν : ℝ, GalerkinStructurePreserved ν
/-- Paper: Galerkin solutions from smooth periodic data stay Hermitian and divergence-free. -/
def paper_claim_galerkinStruct : Prop :=
  ∀ ν : ℝ, ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum u₀ →
    ∀ (N : ℕ) (T : ℝ) (α : ℝ → pBox N → Fin 3 → ℂ), pGalSol N ν u₀ T α →
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        (∀ (k : Fin 3 → ℤ) (i : Fin 3),
            pExt N (α t) (-k) i = (starRingEnd ℂ) (pExt N (α t) k i)) ∧
          ∀ k : Fin 3 → ℤ, ∑ i : Fin 3, ((k i : ℝ) : ℂ) * pExt N (α t) k i = 0

/-- `periodicLogSobolevBKMBound`. -/
def formal_claim_logSobolev : Prop := ∀ s : ℝ, 5 / 2 < s → PeriodicLogSobolevBKMBound s
/-- Paper: the logarithmic Sobolev bound for every `s > 5/2`. -/
def paper_claim_logSobolev : Prop :=
  ∀ s : ℝ, 5 / 2 < s → ∃ K : ℝ, 0 ≤ K ∧
    ∀ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), pDatum v →
      (⨆ x, ‖fderiv ℝ v x‖) ≤
        K * (1 + (⨆ x, ‖paperCurl v x‖) * (1 + Real.log (1 + pHsNorm s v ^ 2)))

/-! ### Bridges for the Galerkin claim -/

/-- The repository mode box and the paper's `B_N` have the same members. -/
theorem mem_modeBox_iff (N : ℕ) (k : Fin 3 → ℤ) : k ∈ TorusFourierNS.modeBox N ↔ k ∈ pBox N :=
  Iff.rfl

/-- Repository Galerkin states of order `N`, read as paper Galerkin states. -/
def toP {N : ℕ} (β : GState N) : pBox N → Fin 3 → ℂ :=
  fun k => β ⟨k.1, (mem_modeBox_iff N k.1).2 k.2⟩

/-- Paper Galerkin states of order `N`, read as repository Galerkin states. -/
def ofP {N : ℕ} (β : pBox N → Fin 3 → ℂ) : GState N :=
  fun k => β ⟨k.1, (mem_modeBox_iff N k.1).1 k.2⟩

theorem toP_ofP {N : ℕ} (β : pBox N → Fin 3 → ℂ) : toP (ofP β) = β := by
  funext k i; rfl

theorem ofP_toP {N : ℕ} (β : GState N) : ofP (toP β) = β := by
  funext k i; rfl

theorem pExt_toP {N : ℕ} (β : GState N) : pExt N (toP β) = extendG β := by
  funext k i
  by_cases h : k ∈ TorusFourierNS.modeBox N
  · have h' : k ∈ pBox N := (mem_modeBox_iff N k).1 h
    simp only [pExt, extendG, dif_pos h', dif_pos h]
    rfl
  · have h' : k ∉ pBox N := fun hh => h ((mem_modeBox_iff N k).2 hh)
    simp only [pExt, extendG, dif_neg h', dif_neg h]

theorem extendG_ofP {N : ℕ} (β : pBox N → Fin 3 → ℂ) : extendG (ofP β) = pExt N β := by
  rw [← pExt_toP, toP_ofP]

theorem sum_box {N : ℕ} (f : (Fin 3 → ℤ) → ℂ) :
    ∑ m : TorusFourierNS.modeBox N, f m.1 = ∑ m : pBox N, f m.1 :=
  Fintype.sum_equiv
    { toFun := fun m => ⟨m.1, (mem_modeBox_iff N m.1).1 m.2⟩
      invFun := fun m => ⟨m.1, (mem_modeBox_iff N m.1).2 m.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => rfl)

theorem pLeray_eq (k : Fin 3 → ℤ) (w : Fin 3 → ℂ) : lerayP k w = pLeray k w := by
  funext i
  simp only [lerayP, pLeray, dot, kvec, ksq]

theorem gal_eq {N : ℕ} (ν : ℝ) (β : GState N) :
    toP (galerkinNSField N ν β) = pGal N ν (toP β) := by
  funext k i
  have hg : galerkinNSField N ν β ⟨k.1, (mem_modeBox_iff N k.1).2 k.2⟩ =
      (-viscCoeff ν k.1) • β ⟨k.1, (mem_modeBox_iff N k.1).2 k.2⟩ +
        -(lerayP k.1 (gconv β β k.1)) := rfl
  have hgc : gconv β β k.1 = fun j => 2 * Real.pi * Complex.I * ∑ m : pBox N,
      (∑ l : Fin 3, pExt N (toP β) m.1 l * (((k.1 - m.1) l : ℤ) : ℂ)) *
        pExt N (toP β) (k.1 - m.1) j := by
    funext j
    simp only [gconv]
    rw [← pExt_toP]
    congr 1
    rw [← sum_box (fun m => (∑ l, pExt N (toP β) m l * (((k.1 - m) l : ℤ) : ℂ)) *
      pExt N (toP β) (k.1 - m) j)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm : β m = pExt N (toP β) m.1 := by
      calc
        β m = extendG β m.1 := (TorusFourierNS.extendG_apply β m).symm
        _ = pExt N (toP β) m.1 := (congrFun (pExt_toP β) m.1).symm
    rw [hm]
  show galerkinNSField N ν β ⟨k.1, (mem_modeBox_iff N k.1).2 k.2⟩ i = pGal N ν (toP β) k i
  rw [hg]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, pGal, hgc, pLeray_eq,
    viscCoeff, ksq, kvec]
  have hb : β ⟨k.1, (mem_modeBox_iff N k.1).2 k.2⟩ i = toP β k i := rfl
  simp only [hb, Complex.real_smul]
  push_cast
  ring

theorem hasDerivAt_state_iff {N : ℕ} (α : ℝ → GState N) (d : GState N) (τ : ℝ) :
    HasDerivAt α d τ ↔ ∀ (k : pBox N) (i : Fin 3),
      HasDerivAt (fun τ' => toP (α τ') k i) (toP d k i) τ := by
  rw [hasDerivAt_pi]
  constructor
  · intro h k i
    exact hasDerivAt_pi.1 (h ⟨k.1, (mem_modeBox_iff N k.1).2 k.2⟩) i
  · intro h k
    exact hasDerivAt_pi.2 fun i => h ⟨k.1, (mem_modeBox_iff N k.1).1 k.2⟩ i

theorem galSol_iff {N : ℕ} (ν : ℝ) (u₀ : VelocityField) (T : ℝ) (α : ℝ → GState N) :
    IsGalerkinSolutionOn N ν (fourierCoeffVF u₀) T α ↔ pGalSol N ν u₀ T (fun τ => toP (α τ)) := by
  simp only [IsGalerkinSolutionOn, pGalSol]
  constructor
  · rintro ⟨h0, hd⟩
    refine ⟨fun k i => ?_, fun τ hτ k i => ?_⟩
    · rw [h0]; rfl
    · have := (hasDerivAt_state_iff α _ τ).1 (hd τ hτ) k i
      rwa [gal_eq] at this
  · rintro ⟨h0, hd⟩
    refine ⟨?_, fun τ hτ => ?_⟩
    · funext k i
      exact h0 ⟨k.1, (mem_modeBox_iff N k.1).1 k.2⟩ i
    · rw [hasDerivAt_state_iff]
      intro k i
      have := hd τ hτ k i
      rwa [gal_eq]

theorem galSol_iff' {N : ℕ} (ν : ℝ) (u₀ : VelocityField) (T : ℝ)
    (α : ℝ → pBox N → Fin 3 → ℂ) :
    IsGalerkinSolutionOn N ν (fourierCoeffVF u₀) T (fun τ => ofP (α τ)) ↔ pGalSol N ν u₀ T α := by
  have h := galSol_iff (N := N) ν u₀ T (fun τ => ofP (α τ))
  simpa only [toP_ofP] using h

/-! ### Correspondences -/

theorem intended_correspondence_energyUncond :
    formal_claim_energyUncond ↔ paper_claim_energyUncond := by
  constructor
  · intro h ν hν u₀ T' u p hs t ht
    have h1 := h ν hν u₀ u p T' ((TruthGate.solOn_iff ν u₀ T' u p).2 hs) t ht
    simp only [TruthGatePaper8.hsSq_norm, TruthGatePaper3.h1Sq_eq] at h1
    exact h1
  · intro h ν hν u₀ u p T' hs t ht
    have h1 := h ν hν u₀ T' u p ((TruthGate.solOn_iff ν u₀ T' u p).1 hs) t ht
    simp only [TruthGatePaper8.hsSq_norm, TruthGatePaper3.h1Sq_eq]
    exact h1

theorem intended_correspondence_galerkinStruct :
    formal_claim_galerkinStruct ↔ paper_claim_galerkinStruct := by
  constructor
  · intro h ν u₀ hu₀ N T α hα t ht
    obtain ⟨hH, hD⟩ := h ν u₀ ((TruthGatePaper.data_iff' u₀).2 hu₀) N T (fun τ => ofP (α τ))
      ((galSol_iff' ν u₀ T α).2 hα) t ht
    rw [extendG_ofP] at hH hD
    exact ⟨hH, hD⟩
  · intro h ν u₀ hu₀ N T α hα t ht
    obtain ⟨hH, hD⟩ := h ν u₀ ((TruthGatePaper.data_iff' u₀).1 hu₀) N T (fun τ => toP (α τ))
      ((galSol_iff ν u₀ T α).1 hα) t ht
    rw [pExt_toP] at hH hD
    exact ⟨hH, hD⟩

theorem intended_correspondence_logSobolev :
    formal_claim_logSobolev ↔ paper_claim_logSobolev := by
  constructor
  · intro h s hs
    obtain ⟨K, hK, hb⟩ := h s hs
    refine ⟨K, hK, fun v hv => ?_⟩
    have := hb v ((TruthGatePaper.data_iff' v).2 hv)
    simp only [gradSupNorm, TruthGate.supNorm_eq, TruthGatePaper8.hsSq_norm] at this
    exact this
  · intro h s hs
    obtain ⟨K, hK, hb⟩ := h s hs
    refine ⟨K, hK, fun v hv => ?_⟩
    have := hb v ((TruthGatePaper.data_iff' v).1 hv)
    simp only [gradSupNorm, TruthGate.supNorm_eq, TruthGatePaper8.hsSq_norm]
    exact this
-- TRUTH-GATE LOCK END

theorem formal_claim_holds_energyUncond : formal_claim_energyUncond :=
  fun _ hν _ _ _ _ hsol _ ht => energy_hasDerivAt_unconditional hν hsol ht
theorem paper_claim_holds_energyUncond : paper_claim_energyUncond :=
  intended_correspondence_energyUncond.mp formal_claim_holds_energyUncond

theorem formal_claim_holds_galerkinStruct : formal_claim_galerkinStruct :=
  fun ν => galerkinStructurePreserved ν
theorem paper_claim_holds_galerkinStruct : paper_claim_galerkinStruct :=
  intended_correspondence_galerkinStruct.mp formal_claim_holds_galerkinStruct

theorem formal_claim_holds_logSobolev : formal_claim_logSobolev :=
  fun _ hs => periodicLogSobolevBKMBound hs
theorem paper_claim_holds_logSobolev : paper_claim_logSobolev :=
  intended_correspondence_logSobolev.mp formal_claim_holds_logSobolev

end TruthGatePaper13
