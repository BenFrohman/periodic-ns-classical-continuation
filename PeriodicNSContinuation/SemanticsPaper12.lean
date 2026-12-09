/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import PeriodicNSContinuation.SemanticsPaper7
import PeriodicNSContinuation.BendingRate
import PeriodicNSContinuation.EnstrophyIdentity
import PeriodicNSContinuation.TetherClaimAttack
import PeriodicNSContinuation.Uniqueness

/-!
# Truth Gate: additional lock "paper-statements-12" (see `TRUTH_GATE.md`)

PAPER_PATH: paper/periodic-ns-classical-continuation.tex
PAPER_SHA256: 2fb2e6869d1906e2f465ec205687c4d722ed9110344edfae9571c756226acb1b
PAPER_SECTION: Section "Further reductions of the open hypothesis (work in progress)", paragraph
"Auxiliary lemmas" (the twelve proved Mathlib-level lemmas that the paper names)

Each claim `X` has `formal_claim_X` (the statement of the repository theorem, with the types `E`, `F`,
`V` in `Type`, the lowest universe level, as the paper states them), `paper_claim_X` (an independent
transcription of the quoted paper sentence, using only Mathlib, the paper-side helpers `pPerp` and
`pTriple` defined below, and the paper-side notions of the earlier locks: `paperCurl`, `pCube`,
`pHolderDir`, `pTetherCtrl`), and `intended_correspondence_X : formal_claim_X ↔ paper_claim_X`. The
paper hypotheses are written, as in the paper's sentences, as one conjunction, so for most claims
`paper_claim_X` is not definitionally equal to `formal_claim_X`; for `tetherFormZero` and
`tetherControlZero` the two are definitionally equal, which is allowed only for the author-approved
closed list of twelve Mathlib-only lemmas (`scripts/defeq_allowed_lemmas.txt`).

The quoted sentences (verbatim from the paper):

PAPER_QUOTE_BEGIN
\lean{eq_zero_of_deriv_le_mul} states: for all reals $L$ and $T$ and all functions $E,E'\colon\mathbb{R}\to\mathbb{R}$, if $E$ is continuous on $[0,T]$, and for every $t\in[0,T)$, $E'(t)$ is the right derivative of $E$ at $t$ and $E'(t)\le L\,E(t)$, and $E(0)\le0$, then $E(t)\le0$ for every $t\in[0,T]$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{riccati_barrier_Ioo} states: for all reals $\alpha$, $\beta$ and $T'$ and all functions $f,f'\colon\mathbb{R}\to\mathbb{R}$, if $\beta\ge0$, $f$ is continuous on $[0,T']$, for every $x\in(0,T')$, $f'(x)$ is the derivative of $f$ at $x$ and $f'(x)\le f(x)\bigl(-\alpha+\beta f(x)^2\bigr)$, $f(x)\ge0$ for every real $x$, and $\beta f(0)^2<\alpha$, then $f(x)\le f(0)$ for every $x\in[0,T']$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{cubic_riccati_barrier} states: for all reals $C$, $\kappa$ and $T'$ and all functions $f,f'\colon\mathbb{R}\to\mathbb{R}$, if $\kappa>0$, $f$ is continuous on $[0,T']$, for every $x\in[0,T')$, $f'(x)$ is the right derivative of $f$ at $x$ and $f'(x)\le C f(x)^2-\kappa f(x)^3$, and $f(0)\ge0$, then $f(x)\le\max\bigl(f(0),C/\kappa\bigr)$ for every $x\in[0,T']$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{uniform_cubic_rate_false_of_scaling} states: there are no reals $d$, $M$, $C$ and $\kappa$ with $M>0$, $\kappa>0$ and $d\le CM^2-\kappa n^2M^3$ for every natural number $n\ge1$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{exp_gronwall_Ioo} states: for all reals $A$ and $T'$ and all functions $f,f'\colon\mathbb{R}\to\mathbb{R}$, if $f$ is continuous on $[0,T']$, and for every $x\in(0,T')$, $f'(x)$ is the derivative of $f$ at $x$ and $f'(x)\le A f(x)$, then $f(x)\le f(0)\,e^{Ax}$ for every $x\in[0,T']$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{gronwall_integrating_factor} states: for every real $T'$ and all functions $f,f',g,G\colon\mathbb{R}\to\mathbb{R}$, if $f$ and $G$ are continuous on $[0,T']$, and for every $x\in(0,T')$, $f'(x)$ is the derivative of $f$ at $x$, $g(x)$ is the derivative of $G$ at $x$ and $f'(x)\le g(x)f(x)$, then $f(x)\le f(0)\,e^{G(x)-G(0)}$ for every $x\in[0,T']$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{inner_perpPart} states: for every real inner product space $V$ and all $t,v\in V$ with $\norm{t}=1$, $\langle t,\,v-\langle t,v\rangle t\rangle=0$; that is, $\langle t,(I-t\otimes t)v\rangle=0$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{hasDerivAt_vortDir_lagrangian} states: for every real inner product space $V$, every function $\omega\colon\mathbb{R}\to V$, every continuous linear map $S\colon V\to V$, every $L\in V$ and all reals $\nu$ and $s$, if $\omega$ has derivative $S\omega(s)+\nu L$ at $s$ and $\omega(s)\ne0$, then $r\mapsto\omega(r)/\abs{\omega(r)}$ has derivative $(I-\mathbf t\otimes\mathbf t)S\mathbf t+\nu\abs{\omega(s)}^{-1}(I-\mathbf t\otimes\mathbf t)L$ at $s$, where $\mathbf t=\omega(s)/\abs{\omega(s)}$ and $(I-\mathbf t\otimes\mathbf t)v=v-\langle\mathbf t,v\rangle\mathbf t$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{abs_cfDepletion_le} states: for all $e,a,b\in\mathbb{R}^3$ with $\norm{e}=1$ and $\norm{a}=1$, $\abs{(e\cdot a)\det(e,a,b)}\le\abs{b-a}$, where $\det(e,a,b)=e_1(a_2b_3-a_3b_2)-e_2(a_1b_3-a_3b_1)+e_3(a_1b_2-a_2b_1)$.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{cfDepletion_le_of_holder} states: for every family $u$ of velocity fields and every real $T$, if $u$ has $\frac12$-H\"older direction on $[0,T)$, then there are reals $\Omega>0$ and $K$ such that for every $t\in[0,T)$, all $x,y\in\mathbb{R}^3$ and every $e\in\mathbb{R}^3$ with $\abs{e}=1$, $\abs{\omega(t)(x)}\ge\Omega$ and $\abs{\omega(t)(y)}\ge\Omega$, one has $\abs{(e\cdot a)\det(e,a,b)}\le K\abs{x-y}^{1/2}$, where $a=\omega(t)(x)/\abs{\omega(t)(x)}$, $b=\omega(t)(y)/\abs{\omega(t)(y)}$ and $\det$ is as in \lean{abs_cfDepletion_le}.
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{tetherForm_zero} states: for all normed groups $E$ and $F$ and all functions $\omega\colon\mathbb{R}^3\to E$ and $g\colon\mathbb{R}^3\to F$, $-0\cdot\int_{[0,1]^3}\norm{\omega(x)}^2\norm{g(x)}^2\dd x=0$ (the Bochner integral).
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\lean{tetherGeometricControl_zero} states: for every family $u$ of velocity fields and every real $T$, $u$ has tether control of strength $0$ on $[0,T)$.
PAPER_QUOTE_END

Scope: this lock covers the twelve auxiliary lemmas of the paper's paragraph "Auxiliary lemmas". Together
with the other locks of `TRUTH_GATE.lock` it covers every statement the paper names as proved; the
remark "A failed route; not formalized" is an explicit non-claim, recorded in `TRUTH_GATE.lock`
(`explicit_non_claims`). Nothing here proves Statement (B), global regularity, or any Clay problem.
-/

namespace TruthGatePaper12

open FeffermanClayNS NavierStokes3D PeriodicNSContinuation TorusFourierNS TruthGate TruthGatePaper
  TruthGatePaper2 TruthGatePaper3 TruthGatePaper5 TruthGatePaper6 TruthGatePaper7 MeasureTheory

-- TRUTH-GATE LOCK BEGIN
/-! ### Paper-side notions (Mathlib only, plus the earlier locks' paper-side notions) -/

/-- Paper: `(I − t ⊗ t) v = v − ⟨t, v⟩ t`. -/
noncomputable def pPerp {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (t v : V) : V :=
  v - inner ℝ t v • t

/-- Paper: `det(e, a, b) = e₁(a₂b₃ − a₃b₂) − e₂(a₁b₃ − a₃b₁) + e₃(a₁b₂ − a₂b₁)`. -/
noncomputable def pTriple (e a b : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  e 0 * (a 1 * b 2 - a 2 * b 1) - e 1 * (a 0 * b 2 - a 2 * b 0) + e 2 * (a 0 * b 1 - a 1 * b 0)

/-! ### The claims -/

/-- `eq_zero_of_deriv_le_mul`. -/
def formal_claim_gronwallZero : Prop :=
  ∀ (E E' : ℝ → ℝ) (L T : ℝ), ContinuousOn E (Set.Icc 0 T) →
    (∀ t ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt E (E' t) (Set.Ici t) t) →
    (∀ t ∈ Set.Ico (0 : ℝ) T, E' t ≤ L * E t) → E 0 ≤ 0 →
    ∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ 0
/-- Paper: Grönwall's lemma with a right derivative. -/
def paper_claim_gronwallZero : Prop :=
  ∀ (E E' : ℝ → ℝ) (L T : ℝ),
    (ContinuousOn E (Set.Icc 0 T) ∧
      (∀ t : ℝ, 0 ≤ t → t < T → HasDerivWithinAt E (E' t) (Set.Ici t) t ∧ E' t ≤ L * E t) ∧
      E 0 ≤ 0) →
    ∀ t : ℝ, 0 ≤ t → t ≤ T → E t ≤ 0

/-- `riccati_barrier_Ioo`. -/
def formal_claim_riccatiBarrier : Prop :=
  ∀ (f f' : ℝ → ℝ) (α β T' : ℝ), 0 ≤ β → ContinuousOn f (Set.Icc 0 T') →
    (∀ x ∈ Set.Ioo (0 : ℝ) T', HasDerivAt f (f' x) x) →
    (∀ x ∈ Set.Ioo (0 : ℝ) T', f' x ≤ f x * (-α + β * f x ^ 2)) →
    (∀ x, 0 ≤ f x) → β * f 0 ^ 2 < α → ∀ x ∈ Set.Icc (0 : ℝ) T', f x ≤ f 0
/-- Paper: the Riccati barrier for `f' ≤ f(−α + β f²)`. -/
def paper_claim_riccatiBarrier : Prop :=
  ∀ (f f' : ℝ → ℝ) (α β T' : ℝ),
    (0 ≤ β ∧ ContinuousOn f (Set.Icc 0 T') ∧
      (∀ x : ℝ, 0 < x → x < T' →
        HasDerivAt f (f' x) x ∧ f' x ≤ f x * (-α + β * f x ^ 2)) ∧
      (∀ x : ℝ, 0 ≤ f x) ∧ β * f 0 ^ 2 < α) →
    ∀ x : ℝ, 0 ≤ x → x ≤ T' → f x ≤ f 0

/-- `cubic_riccati_barrier`. -/
def formal_claim_cubicBarrier : Prop :=
  ∀ (f f' : ℝ → ℝ) (C κ T' : ℝ), 0 < κ → ContinuousOn f (Set.Icc 0 T') →
    (∀ x ∈ Set.Ico (0 : ℝ) T', HasDerivWithinAt f (f' x) (Set.Ici x) x) →
    (∀ x ∈ Set.Ico (0 : ℝ) T', f' x ≤ C * f x ^ 2 - κ * f x ^ 3) → 0 ≤ f 0 →
    ∀ x ∈ Set.Icc (0 : ℝ) T', f x ≤ max (f 0) (C / κ)
/-- Paper: the cubic barrier for `f' ≤ C f² − κ f³`. -/
def paper_claim_cubicBarrier : Prop :=
  ∀ (f f' : ℝ → ℝ) (C κ T' : ℝ),
    (0 < κ ∧ ContinuousOn f (Set.Icc 0 T') ∧
      (∀ x : ℝ, 0 ≤ x → x < T' →
        HasDerivWithinAt f (f' x) (Set.Ici x) x ∧ f' x ≤ C * f x ^ 2 - κ * f x ^ 3) ∧
      0 ≤ f 0) →
    ∀ x : ℝ, 0 ≤ x → x ≤ T' → f x ≤ max (f 0) (C / κ)

/-- `uniform_cubic_rate_false_of_scaling`. -/
def formal_claim_cubicRateFalse : Prop :=
  ∀ d M C κ : ℝ, 0 < M → 0 < κ →
    (∀ n : ℕ, 1 ≤ n → d ≤ C * M ^ 2 - κ * (n : ℝ) ^ 2 * M ^ 3) → False
/-- Paper: no reals `d, M, C, κ` satisfy the scaling inequalities for every `n ≥ 1`. -/
def paper_claim_cubicRateFalse : Prop :=
  ¬ ∃ d M C κ : ℝ, 0 < M ∧ 0 < κ ∧
    ∀ n : ℕ, 1 ≤ n → d ≤ C * M ^ 2 - κ * (n : ℝ) ^ 2 * M ^ 3

/-- `exp_gronwall_Ioo`. -/
def formal_claim_expGronwall : Prop :=
  ∀ (f f' : ℝ → ℝ) (A T' : ℝ), ContinuousOn f (Set.Icc 0 T') →
    (∀ x ∈ Set.Ioo (0 : ℝ) T', HasDerivAt f (f' x) x) →
    (∀ x ∈ Set.Ioo (0 : ℝ) T', f' x ≤ A * f x) →
    ∀ x ∈ Set.Icc (0 : ℝ) T', f x ≤ f 0 * Real.exp (A * x)
/-- Paper: the linear Grönwall lemma. -/
def paper_claim_expGronwall : Prop :=
  ∀ (f f' : ℝ → ℝ) (A T' : ℝ),
    (ContinuousOn f (Set.Icc 0 T') ∧
      (∀ x : ℝ, 0 < x → x < T' → HasDerivAt f (f' x) x ∧ f' x ≤ A * f x)) →
    ∀ x : ℝ, 0 ≤ x → x ≤ T' → f x ≤ f 0 * Real.exp (A * x)

/-- `gronwall_integrating_factor`. -/
def formal_claim_gronwallFactor : Prop :=
  ∀ (f f' g G : ℝ → ℝ) (T' : ℝ), ContinuousOn f (Set.Icc 0 T') → ContinuousOn G (Set.Icc 0 T') →
    (∀ x ∈ Set.Ioo (0 : ℝ) T', HasDerivAt f (f' x) x) →
    (∀ x ∈ Set.Ioo (0 : ℝ) T', HasDerivAt G (g x) x) →
    (∀ x ∈ Set.Ioo (0 : ℝ) T', f' x ≤ g x * f x) →
    ∀ x ∈ Set.Icc (0 : ℝ) T', f x ≤ f 0 * Real.exp (G x - G 0)
/-- Paper: Grönwall's lemma with a time-dependent rate `g = G'`. -/
def paper_claim_gronwallFactor : Prop :=
  ∀ (f f' g G : ℝ → ℝ) (T' : ℝ),
    (ContinuousOn f (Set.Icc 0 T') ∧ ContinuousOn G (Set.Icc 0 T') ∧
      (∀ x : ℝ, 0 < x → x < T' →
        HasDerivAt f (f' x) x ∧ HasDerivAt G (g x) x ∧ f' x ≤ g x * f x)) →
    ∀ x : ℝ, 0 ≤ x → x ≤ T' → f x ≤ f 0 * Real.exp (G x - G 0)

/-- `inner_perpPart`. -/
def formal_claim_innerPerp : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (t : V), ‖t‖ = 1 → ∀ v : V,
    inner ℝ t (perpPart t v) = 0
/-- Paper: the orthogonal part `(I − t ⊗ t) v` is orthogonal to `t`. -/
def paper_claim_innerPerp : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (t v : V),
    ‖t‖ = 1 → inner ℝ t (pPerp t v) = 0

/-- `hasDerivAt_vortDir_lagrangian`. -/
def formal_claim_vortDirIdentity : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ω : ℝ → V) (S : V →L[ℝ] V)
    (L : V) (ν s : ℝ), HasDerivAt ω (S (ω s) + ν • L) s → ω s ≠ 0 →
      HasDerivAt (fun r => ‖ω r‖⁻¹ • ω r)
        (perpPart (‖ω s‖⁻¹ • ω s) (S (‖ω s‖⁻¹ • ω s)) +
          (ν * ‖ω s‖⁻¹) • perpPart (‖ω s‖⁻¹ • ω s) L) s
/-- Paper: the pointwise identity for the derivative of the direction `ω / |ω|`. -/
def paper_claim_vortDirIdentity : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ω : ℝ → V) (S : V →L[ℝ] V)
    (L : V) (ν s : ℝ), (HasDerivAt ω (S (ω s) + ν • L) s ∧ ω s ≠ 0) →
      HasDerivAt (fun r => ‖ω r‖⁻¹ • ω r)
        (pPerp (‖ω s‖⁻¹ • ω s) (S (‖ω s‖⁻¹ • ω s)) +
          (ν * ‖ω s‖⁻¹) • pPerp (‖ω s‖⁻¹ • ω s) L) s

/-- `abs_cfDepletion_le`. -/
def formal_claim_cfDepletionBound : Prop :=
  ∀ e a b : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 → ‖a‖ = 1 → |cfDepletion e a b| ≤ ‖b - a‖
/-- Paper: `|(e · a) det(e, a, b)| ≤ |b − a|` for unit vectors `e, a`. -/
def paper_claim_cfDepletionBound : Prop :=
  ∀ e a b : EuclideanSpace ℝ (Fin 3), (‖e‖ = 1 ∧ ‖a‖ = 1) →
    |inner ℝ e a * pTriple e a b| ≤ ‖b - a‖

/-- `cfDepletion_le_of_holder`. -/
def formal_claim_cfDepletionHolder : Prop :=
  ∀ (u : TimeDependentVelocity) (T : ℝ), VortDirHolderHalf u T →
    ∃ Ω K : ℝ, 0 < Ω ∧ ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x y : T3, ∀ e : EuclideanSpace ℝ (Fin 3),
      ‖e‖ = 1 → Ω ≤ ‖vorticity (u t) x‖ → Ω ≤ ‖vorticity (u t) y‖ →
        |cfDepletion e (‖vorticity (u t) x‖⁻¹ • vorticity (u t) x)
            (‖vorticity (u t) y‖⁻¹ • vorticity (u t) y)| ≤ K * Real.sqrt ‖x - y‖
/-- Paper: under `½`-Hölder direction the depletion factor is `≤ K |x − y|^{1/2}`. -/
def paper_claim_cfDepletionHolder : Prop :=
  ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (T : ℝ), pHolderDir u T →
    ∃ Ω K : ℝ, 0 < Ω ∧ ∀ t : ℝ, 0 ≤ t → t < T → ∀ x y e : EuclideanSpace ℝ (Fin 3),
      (‖e‖ = 1 ∧ Ω ≤ ‖paperCurl (u t) x‖ ∧ Ω ≤ ‖paperCurl (u t) y‖) →
        |inner ℝ e (‖paperCurl (u t) x‖⁻¹ • paperCurl (u t) x) *
            pTriple e (‖paperCurl (u t) x‖⁻¹ • paperCurl (u t) x)
              (‖paperCurl (u t) y‖⁻¹ • paperCurl (u t) y)| ≤ K * Real.sqrt ‖x - y‖

/-- `tetherForm_zero`. -/
def formal_claim_tetherFormZero : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F] (ω : T3 → E) (g : T3 → F),
    tetherForm 0 ω g = 0
/-- Paper: `−0 · ∫ |ω|² |g|² = 0`. -/
def paper_claim_tetherFormZero : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
    (ω : EuclideanSpace ℝ (Fin 3) → E) (g : EuclideanSpace ℝ (Fin 3) → F),
    -(0 : ℝ) * pCube (fun x => ‖ω x‖ ^ 2 * ‖g x‖ ^ 2) = 0

/-- `tetherGeometricControl_zero`. -/
def formal_claim_tetherControlZero : Prop :=
  ∀ (u : TimeDependentVelocity) (T : ℝ), TetherGeometricControl 0 u T
/-- Paper: every `u` has tether control of strength `0` on `[0, T)`. -/
def paper_claim_tetherControlZero : Prop :=
  ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (T : ℝ), pTetherCtrl 0 u T

/-! ### Correspondences -/

theorem intended_correspondence_gronwallZero :
    formal_claim_gronwallZero ↔ paper_claim_gronwallZero := by
  constructor
  · rintro h E E' L T ⟨hc, hd, h0⟩ t ht0 htT
    exact h E E' L T hc (fun s hs => (hd s hs.1 hs.2).1) (fun s hs => (hd s hs.1 hs.2).2) h0 t
      ⟨ht0, htT⟩
  · intro h E E' L T hc hd hb h0 t ht
    exact h E E' L T
      ⟨hc, fun s h1 h2 => ⟨hd s ⟨h1, h2⟩, hb s ⟨h1, h2⟩⟩, h0⟩ t ht.1 ht.2

theorem intended_correspondence_riccatiBarrier :
    formal_claim_riccatiBarrier ↔ paper_claim_riccatiBarrier := by
  constructor
  · rintro h f f' α β T' ⟨hβ, hf, hd, hnn, hsmall⟩ x hx0 hxT
    exact h f f' α β T' hβ hf (fun s hs => (hd s hs.1 hs.2).1) (fun s hs => (hd s hs.1 hs.2).2)
      hnn hsmall x ⟨hx0, hxT⟩
  · intro h f f' α β T' hβ hf hd hle hnn hsmall x hx
    exact h f f' α β T'
      ⟨hβ, hf, fun s h1 h2 => ⟨hd s ⟨h1, h2⟩, hle s ⟨h1, h2⟩⟩, hnn, hsmall⟩ x hx.1 hx.2

theorem intended_correspondence_cubicBarrier :
    formal_claim_cubicBarrier ↔ paper_claim_cubicBarrier := by
  constructor
  · rintro h f f' C κ T' ⟨hκ, hf, hd, h0⟩ x hx0 hxT
    exact h f f' C κ T' hκ hf (fun s hs => (hd s hs.1 hs.2).1) (fun s hs => (hd s hs.1 hs.2).2)
      h0 x ⟨hx0, hxT⟩
  · intro h f f' C κ T' hκ hf hd hle h0 x hx
    exact h f f' C κ T'
      ⟨hκ, hf, fun s h1 h2 => ⟨hd s ⟨h1, h2⟩, hle s ⟨h1, h2⟩⟩, h0⟩ x hx.1 hx.2

theorem intended_correspondence_cubicRateFalse :
    formal_claim_cubicRateFalse ↔ paper_claim_cubicRateFalse := by
  constructor
  · rintro h ⟨d, M, C, κ, hM, hκ, hn⟩
    exact h d M C κ hM hκ hn
  · intro h d M C κ hM hκ hn
    exact h ⟨d, M, C, κ, hM, hκ, hn⟩

theorem intended_correspondence_expGronwall :
    formal_claim_expGronwall ↔ paper_claim_expGronwall := by
  constructor
  · rintro h f f' A T' ⟨hf, hd⟩ x hx0 hxT
    exact h f f' A T' hf (fun s hs => (hd s hs.1 hs.2).1) (fun s hs => (hd s hs.1 hs.2).2) x
      ⟨hx0, hxT⟩
  · intro h f f' A T' hf hd hle x hx
    exact h f f' A T' ⟨hf, fun s h1 h2 => ⟨hd s ⟨h1, h2⟩, hle s ⟨h1, h2⟩⟩⟩ x hx.1 hx.2

theorem intended_correspondence_gronwallFactor :
    formal_claim_gronwallFactor ↔ paper_claim_gronwallFactor := by
  constructor
  · rintro h f f' g G T' ⟨hf, hG, hd⟩ x hx0 hxT
    exact h f f' g G T' hf hG (fun s hs => (hd s hs.1 hs.2).1)
      (fun s hs => (hd s hs.1 hs.2).2.1) (fun s hs => (hd s hs.1 hs.2).2.2) x ⟨hx0, hxT⟩
  · intro h f f' g G T' hf hG hd hGd hle x hx
    exact h f f' g G T'
      ⟨hf, hG, fun s h1 h2 => ⟨hd s ⟨h1, h2⟩, hGd s ⟨h1, h2⟩, hle s ⟨h1, h2⟩⟩⟩ x hx.1 hx.2

theorem intended_correspondence_innerPerp :
    formal_claim_innerPerp ↔ paper_claim_innerPerp := by
  constructor
  · intro h V _ _ t v ht
    exact h V t ht v
  · intro h V _ _ t ht v
    exact h V t v ht

theorem intended_correspondence_vortDirIdentity :
    formal_claim_vortDirIdentity ↔ paper_claim_vortDirIdentity := by
  constructor
  · rintro h V _ _ ω S L ν s ⟨hd, h0⟩
    exact h V ω S L ν s hd h0
  · intro h V _ _ ω S L ν s hd h0
    exact h V ω S L ν s ⟨hd, h0⟩

theorem intended_correspondence_cfDepletionBound :
    formal_claim_cfDepletionBound ↔ paper_claim_cfDepletionBound := by
  constructor
  · rintro h e a b ⟨he, ha⟩
    exact h e a b he ha
  · intro h e a b he ha
    exact h e a b ⟨he, ha⟩

theorem intended_correspondence_cfDepletionHolder :
    formal_claim_cfDepletionHolder ↔ paper_claim_cfDepletionHolder := by
  constructor
  · intro h u T hH
    obtain ⟨Ω, K, hΩ, hK⟩ := h u T hH
    refine ⟨Ω, K, hΩ, ?_⟩
    rintro t ht0 htT x y e ⟨he, hx, hy⟩
    exact hK t ⟨ht0, htT⟩ x y e he hx hy
  · intro h u T hH
    obtain ⟨Ω, K, hΩ, hK⟩ := h u T hH
    refine ⟨Ω, K, hΩ, ?_⟩
    intro t ht x y e he hx hy
    exact hK t ht.1 ht.2 x y e ⟨he, hx, hy⟩

theorem intended_correspondence_tetherFormZero :
    formal_claim_tetherFormZero ↔ paper_claim_tetherFormZero := by
  constructor
  · intro h E F _ _ ω g
    first
      | exact h E F ω g
      | simp
  · intro h E F _ _ ω g
    first
      | exact h E F ω g
      | simp [tetherForm]

theorem intended_correspondence_tetherControlZero :
    formal_claim_tetherControlZero ↔ paper_claim_tetherControlZero := by
  constructor
  · intro h u T
    exact h u T
  · intro h u T
    exact h u T
-- TRUTH-GATE LOCK END

theorem formal_claim_holds_gronwallZero : formal_claim_gronwallZero := by
  intro E E' L T hc hd hb h0
  exact PeriodicNSContinuation.Corrected.eq_zero_of_deriv_le_mul hc hd hb h0
theorem paper_claim_holds_gronwallZero : paper_claim_gronwallZero :=
  intended_correspondence_gronwallZero.mp formal_claim_holds_gronwallZero

theorem formal_claim_holds_riccatiBarrier : formal_claim_riccatiBarrier := by
  intro f f' α β T' hβ hf hd hle hnn hsmall
  exact PeriodicNSContinuation.riccati_barrier_Ioo hβ hf hd hle hnn hsmall
theorem paper_claim_holds_riccatiBarrier : paper_claim_riccatiBarrier :=
  intended_correspondence_riccatiBarrier.mp formal_claim_holds_riccatiBarrier

theorem formal_claim_holds_cubicBarrier : formal_claim_cubicBarrier := by
  intro f f' C κ T' hκ hf hd hle h0
  exact PeriodicNSContinuation.cubic_riccati_barrier hκ hf hd hle h0
theorem paper_claim_holds_cubicBarrier : paper_claim_cubicBarrier :=
  intended_correspondence_cubicBarrier.mp formal_claim_holds_cubicBarrier

theorem formal_claim_holds_cubicRateFalse : formal_claim_cubicRateFalse := by
  intro d M C κ hM hκ hn
  exact PeriodicNSContinuation.uniform_cubic_rate_false_of_scaling hM hκ hn
theorem paper_claim_holds_cubicRateFalse : paper_claim_cubicRateFalse :=
  intended_correspondence_cubicRateFalse.mp formal_claim_holds_cubicRateFalse

theorem formal_claim_holds_expGronwall : formal_claim_expGronwall := by
  intro f f' A T' hf hd hle
  exact PeriodicNSContinuation.exp_gronwall_Ioo hf hd hle
theorem paper_claim_holds_expGronwall : paper_claim_expGronwall :=
  intended_correspondence_expGronwall.mp formal_claim_holds_expGronwall

theorem formal_claim_holds_gronwallFactor : formal_claim_gronwallFactor := by
  intro f f' g G T' hf hG hd hGd hle
  exact PeriodicNSContinuation.gronwall_integrating_factor hf hG hd hGd hle
theorem paper_claim_holds_gronwallFactor : paper_claim_gronwallFactor :=
  intended_correspondence_gronwallFactor.mp formal_claim_holds_gronwallFactor

theorem formal_claim_holds_innerPerp : formal_claim_innerPerp := by
  intro V _ _ t ht v
  exact PeriodicNSContinuation.inner_perpPart ht v
theorem paper_claim_holds_innerPerp : paper_claim_innerPerp :=
  intended_correspondence_innerPerp.mp formal_claim_holds_innerPerp

theorem formal_claim_holds_vortDirIdentity : formal_claim_vortDirIdentity := by
  intro V _ _ ω S L ν s hd h0
  exact PeriodicNSContinuation.hasDerivAt_vortDir_lagrangian hd h0
theorem paper_claim_holds_vortDirIdentity : paper_claim_vortDirIdentity :=
  intended_correspondence_vortDirIdentity.mp formal_claim_holds_vortDirIdentity

theorem formal_claim_holds_cfDepletionBound : formal_claim_cfDepletionBound := by
  intro e a b he ha
  exact PeriodicNSContinuation.abs_cfDepletion_le he ha
theorem paper_claim_holds_cfDepletionBound : paper_claim_cfDepletionBound :=
  intended_correspondence_cfDepletionBound.mp formal_claim_holds_cfDepletionBound

theorem formal_claim_holds_cfDepletionHolder : formal_claim_cfDepletionHolder := by
  intro u T h
  exact PeriodicNSContinuation.cfDepletion_le_of_holder h
theorem paper_claim_holds_cfDepletionHolder : paper_claim_cfDepletionHolder :=
  intended_correspondence_cfDepletionHolder.mp formal_claim_holds_cfDepletionHolder

theorem formal_claim_holds_tetherFormZero : formal_claim_tetherFormZero := by
  intro E F _ _ ω g
  exact PeriodicNSContinuation.tetherForm_zero ω g
theorem paper_claim_holds_tetherFormZero : paper_claim_tetherFormZero :=
  intended_correspondence_tetherFormZero.mp formal_claim_holds_tetherFormZero

theorem formal_claim_holds_tetherControlZero : formal_claim_tetherControlZero := by
  intro u T
  exact PeriodicNSContinuation.tetherGeometricControl_zero u T
theorem paper_claim_holds_tetherControlZero : paper_claim_tetherControlZero :=
  intended_correspondence_tetherControlZero.mp formal_claim_holds_tetherControlZero

end TruthGatePaper12
