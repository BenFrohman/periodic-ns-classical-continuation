# periodic-ns-classical-continuation

[![Kernel certificate](https://github.com/BenFrohman/periodic-ns-classical-continuation/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/periodic-ns-classical-continuation/actions/workflows/kernel-certificate.yml) [![Layout and headers](https://github.com/BenFrohman/periodic-ns-classical-continuation/actions/workflows/layout.yml/badge.svg?branch=main)](https://github.com/BenFrohman/periodic-ns-classical-continuation/actions/workflows/layout.yml) [![Lean header](https://github.com/BenFrohman/periodic-ns-classical-continuation/actions/workflows/lean-header.yml/badge.svg?branch=main)](https://github.com/BenFrohman/periodic-ns-classical-continuation/actions/workflows/lean-header.yml) [![Lean](https://github.com/BenFrohman/periodic-ns-classical-continuation/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/BenFrohman/periodic-ns-classical-continuation/actions/workflows/lean.yml) [![truth-gate](https://github.com/BenFrohman/periodic-ns-classical-continuation/actions/workflows/truth-gate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/periodic-ns-classical-continuation/actions/workflows/truth-gate.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

Author: [Benjamin Stanley Frohman](https://orcid.org/0009-0006-7068-3718) (ORCID 0009-0006-7068-3718). Licensed under [Apache-2.0](LICENSE); see [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff). Zenodo DOI: [10.5281/zenodo.23842555](https://doi.org/10.5281/zenodo.23842555).


## Current official CI kernel certificate

[certificates/kernel-certificate-run48286157934-f2efd937/](certificates/kernel-certificate-run48286157934-f2efd937/) holds the unmodified CI artifact from [run 48286157934](https://github.com/BenFrohman/periodic-ns-classical-continuation/actions/runs/48286157934) on commit `f2efd937` (main), whose Lean sources match this branch. Quoted from its files:
- `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- `Build completed successfully (8383 jobs).`
- `RESULT: 0 hits`
- `AUDIT PASS: 1370 theorems in 90 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- `RESULT: 92 of 92 modules replayed through the kernel, 0 failures`

The earlier certificate files in `certificates/` (run 46532404788) are kept unchanged as history.

## Kernel certificate

Kernel certificate: the GitHub Actions `Kernel certificate` run for commit `d47dcfc` (`main`), [CI run 46532404788](https://github.com/BenFrohman/periodic-ns-classical-continuation/actions/runs/46532404788), conclusion `success`. Its files are committed unedited in [`certificates/`](certificates/): [build.log](certificates/build.log), [sorry-scan.txt](certificates/sorry-scan.txt), [axioms.raw.txt](certificates/axioms.raw.txt), [axioms.txt](certificates/axioms.txt), [leanchecker.txt](certificates/leanchecker.txt), [environment.txt](certificates/environment.txt), [modules.txt](certificates/modules.txt) and the generated audit file [KernelCertificateAudit.lean.txt](certificates/KernelCertificateAudit.lean.txt). Their result lines, verbatim:

```
Build completed successfully (8369 jobs).
RESULT: 0 hits
AUDIT PASS: 1052 theorems in 77 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)
RESULT: 78 of 78 modules replayed through the kernel, 0 failures
```

The repository's `truth-gate` check (paper ↔ Lean lock, [TRUTH_GATE.md](TRUTH_GATE.md)) is red on the same commit only for the expected partial-lock items ([run 46532404774](https://github.com/BenFrohman/periodic-ns-classical-continuation/actions/runs/46532404774), `TRUTH GATE STATIC FAIL (6 problems)`, `VERDICT: FAIL (LOCK-FORM, UNCLASSIFIED). Kernel checks passed: no math was found false.`). The lock files `PeriodicNSContinuation/Semantics*.lean` are built and audited by `truth-gate`, not by this certificate. The lock-form findings are the partial locks (`certifying` and `whole_paper` false), which do not yet cover the whole paper; partial locks are merged only under the author's override and are non-certifying. This certificate covers the Lean development, not the paper's English wording.

## Reproducibility

| Item | Value |
|---|---|
| Commit | `d47dcfca0473235a9a082666a5aa69d1d6b832e6` |
| `lean-toolchain` | `leanprover/lean4:v4.30.0-rc1` |
| Lean | `Lean (version 4.30.0-rc1, x86_64-unknown-linux-gnu, commit 714601baf118066cbf3f282361339c6d06665b2a, Release)` |
| Lake | `Lake version 5.0.0-src+714601b (Lean version 4.30.0-rc1)` |
| elan | installed by CI from `elan-init.sh` (`--default-toolchain none`); the toolchain comes from `lean-toolchain`; the elan version is not recorded |
| Mathlib | `0c154d67103f74be3a0f2c509f72ccbf5be9f2a7` (`lake-manifest.json`, inputRev `v4.30.0-rc1`) |
| Dependencies | `FeffermanClayNS` @ `ebcf109`, `WeightedEnstrophy` @ `1df4652`, `TorusFourierNS` @ `e63af4e` |
| CI run | [Kernel certificate, run 46532404788](https://github.com/BenFrohman/periodic-ns-classical-continuation/actions/runs/46532404788), push to `main`, 30 November 2026, 17:05 CST, conclusion `success` |

One-command rebuild (the steps the `Kernel certificate` workflow runs; Mathlib is downloaded from the cache and never rebuilt):

```
git clone https://github.com/BenFrohman/periodic-ns-classical-continuation.git && cd periodic-ns-classical-continuation && git checkout d47dcfca0473235a9a082666a5aa69d1d6b832e6 && lake exe cache get && lake build
```

The full check that the workflow runs after the build (sorry scan, then `#print axioms` on every theorem through `Lean.collectAxioms`):

```
python3 certificates/tools/sorry_scan.py && A=$(mktemp -d) && python3 certificates/tools/gen_audit.py $A/KernelCertificateAudit.lean $A/modules.txt && lake env lean $A/KernelCertificateAudit.lean > $A/axioms.raw.txt && python3 certificates/tools/check_audit.py $A/axioms.raw.txt | tail -n 1
```

`#print axioms` output from that CI run, quoted verbatim from [certificates/axioms.raw.txt](certificates/axioms.raw.txt) and [certificates/axioms.txt](certificates/axioms.txt):

```
'PeriodicNSContinuation.clay_B_exact_of_integrability' depends on axioms: [propext, Classical.choice, Quot.sound] [module PeriodicNSContinuation.BKMFinal]
'PeriodicNSContinuation.periodicBKMIntegrability_iff_globalLifespan' depends on axioms: [propext, Classical.choice, Quot.sound] [module PeriodicNSContinuation.IntegrabilityAttack]
'PeriodicNSContinuation.clay_B_exact_of_globalLifespan' depends on axioms: [propext, Classical.choice, Quot.sound] [module PeriodicNSContinuation.IntegrabilityAttack]
AUDIT PASS: 1052 theorems in 77 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)
```

These are statements about proofs, not about open problems: `clay_B_exact_of_integrability` is conditional on `PeriodicBKMIntegrability`, which remains the sole open named hypothesis of the headline theorem. Nothing here solves the Clay problem or proves Navier–Stokes regularity.

> **Work in progress.** Draft formalization; results are stated with their exact status (proved unconditionally / conditional on named Props). Nothing here solves the Clay problem or proves Navier–Stokes regularity.
>
> **DOIs:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23842555.svg)](https://doi.org/10.5281/zenodo.23842555) main paper concept [10.5281/zenodo.23842555](https://doi.org/10.5281/zenodo.23842555), this version (v12) [10.5281/zenodo.24484161](https://doi.org/10.5281/zenodo.24484161); reduction paper [10.5281/zenodo.23842295](https://doi.org/10.5281/zenodo.23842295)


## How to cite / What is claimed

In Lean 4 with Mathlib, we give a machine-checked reduction of Clay Millennium Statement (B) (periodic Navier–Stokes on $\mathbb{T}^3$) to the single hypothesis `PeriodicBKMIntegrability`. We prove this hypothesis is equivalent to global existence of smooth solutions for every smooth periodic initial field. The BKM criterion and H³ control are proved unconditionally, using only the standard axioms. `PeriodicBKMIntegrability` remains open.

The equivalence of vorticity integrability with continuation of smooth solutions is classical (Beale–Kato–Majda, 1984); the novelty here is the complete, `sorry`-free formalization.

Cite as: Benjamin Stanley Frohman, *A Lean-verified conditional reduction of periodic Navier–Stokes regularity on $\mathbb{T}^3$ to a single integrability hypothesis*, DOI [10.5281/zenodo.23842295](https://doi.org/10.5281/zenodo.23842295); main paper concept DOI [10.5281/zenodo.23842555](https://doi.org/10.5281/zenodo.23842555), this version (v12) DOI [10.5281/zenodo.24484161](https://doi.org/10.5281/zenodo.24484161).


Lean 4 + Mathlib formalization of the classical continuation steps used by the Statement (B)
route in `fefferman-clay-navier-stokes` (pinned at commit `ebcf109`, which has the corrected
definitions). It does **not** solve the Clay Navier–Stokes problem; the open step
`PeriodicBKMIntegrability` remains a hypothesis.

Build: `lake build`. Axiom check: `lake env lean AxiomAudit.lean` (only `propext`,
`Classical.choice`, `Quot.sound`; no `sorry`). Audit at commit `33e0cbf`: **1048** theorems and
**285** definitions in `PeriodicNSContinuation`; headline `#print axioms` results are in
[`AXIOMS.md`](AXIOMS.md).

Dependencies: Mathlib, `fefferman-clay-navier-stokes` @ `ebcf109`,
`weighted-enstrophy-identities` @ `1df4652` (for `torusIntegral` and its derivative).

## Modeling (T³ as ℝ³ + ℤ³-periodicity)

Clay Statement (B) and the BKM statements in this repository are stated for smooth
$\mathbb{Z}^3$-periodic fields on $\mathbb{R}^3$, not for a native $\mathbb{T}^3$ manifold type.
In the pinned dependency `fefferman-clay-navier-stokes`, `T3 := EuclideanSpace ℝ (Fin 3)` stands in
for $\mathbb{T}^3$ at the type level, with `IsZ3Periodic` enforcing periodicity. Momentum is
`navier_stokes_eq_Ici`; solutions are `IsPeriodicSmoothSolution` (smooth periodic $(u,p)$,
divergence-free, $u(0)=u_0$). Energy and related estimates use the unit-cell integral
`torusIntegral` over $[0,1]^3$, not $\int_{\mathbb{R}^3}$, because a nonzero periodic field is not
in $L^2(\mathbb{R}^3)$. This model is the setting of every Clay claim below, including
`Clay_B_exact` and `clay_B_exact_of_integrability`.

## Fully proved

* `periodicEnergyDifferenceEstimate (hν : 0 ≤ ν) : PeriodicEnergyDifferenceEstimate ν`
  (`Energy.lean`). For two classical periodic solutions with the same data, with `w = u − v`,
  `E(t) = ∫_{[0,1]³} |w|²` satisfies `E' ≤ 2C E`, where `C` bounds `‖∇v‖` on `[0,T] × [0,1]³`.
  Supporting files: `TorusIntegral.lean` (positivity), `TorusField.lean` (periodic divergence
  theorem on the unit cell), `FieldIdentities.lean` (divergence-form identities for the
  convective, viscous and pressure terms), `Clamp.lean` (time extension used to differentiate E).
* Pressure is unique up to a function of time: `normP_eq_of_velocity_eq`.
* Grönwall step: `eq_zero_of_deriv_le_mul`, `periodicVelocityUniqueness_of_energy`.
* Maximal solution by gluing: `periodicMaximalSolution_of_uniqueness`.
* `periodicGlobalOfTstarTop` (no hypotheses).
* Reductions `clay_B_exact_of_corrected_route` and `clay_B_exact_of_corrected_route'`
  (the second has no energy hypothesis).

## Still hypotheses (named Props)

* `PeriodicLocalExistence` — **proved** for `ν ≥ 0` by `periodicLocalExistence_of_nonneg` (LocalExistenceProof.lean); no longer a hypothesis of the headline Clay reduction.
* `PeriodicBKMCriterion` — **proved** unconditionally as `periodicBKMCriterion` (BKMFinal.lean); earlier sections reduce it to `PeriodicBKMHsControl`, which is also proved at $s=3$.
* `PeriodicBKMIntegrability` — **open**. This is the **only** hypothesis of `clay_B_exact_of_integrability`. It is equivalent to `PeriodicGlobalLifespan` and carries the Clay core.
* Side-route open Props (tether / direction / Riccati / classical citations such as
  `PeriodicTetherCubicRate`, `PeriodicVorticityAPrioriBound`, `PeriodicDirectionCriterion`,
  `PeriodicDirectionRegularity`, `PeriodicBendingRateHiddenProperty`,
  `PeriodicDirectionEnstrophyGrowthL1`, `PeriodicH1BlowupCriterion`,
  `PeriodicHolderStretchingEstimate`, `PeriodicH2SmoothingRateStd`,
  `PeriodicH2RootTimeIntegrable`, `PeriodicH3SmoothingRate`, and similar named Props in
  IntegrabilityAttack / BendingRate / ClassicalSteps) remain **open** and are **not** used by
  `clay_B_exact_of_integrability`. They label alternative attack routes only.
* `PeriodicPhysicalCommutatorBound C` (s = 3, coined) — proved sufficient for `PeriodicFourierCommutatorBound 3 C`, and now **proved** (`periodicPhysicalCommutatorBound`, CommutatorAssembly.lean), with C = 2·64·315·64·(4π²)³.

## Attacking `PeriodicBKMIntegrability` (`PeriodicNSContinuation/IntegrabilityAttack.lean`)

Work in progress. This section does **not** prove `PeriodicBKMIntegrability`. **Clay is not solved.**
Names are coined unless they come from FeffermanClayNS. Side-route open Props introduced below
(tether cubic rate, direction regularity, Riccati / Ladyzhenskaya routes, classical citations, …)
are **open** and are **not** inputs to `clay_B_exact_of_integrability`; that theorem uses only
`PeriodicBKMIntegrability`.

| Statement (Lean name) | Status |
|---|---|
| `integrableOn_vorticity_of_lt_tstar`: `T < T*` ⇒ `∫₀ᵀ ‖ω‖_∞ < ∞` (short time / below the lifespan) | **proved** |
| `periodicBKMIntegrability_iff_globalLifespan`: `PeriodicBKMIntegrability ν ↔ PeriodicGlobalLifespan ν` (`T* = ⊤` for all smooth data) | **proved** |
| `clay_B_exact_of_globalLifespan` | proved, conditional on `PeriodicGlobalLifespan` (open) |
| `integrability_of_smallDataGlobal` (Route 2, small data) | proved from the named `PeriodicSmallDataGlobal ν N ε` (classical for e.g. Fujita–Kato `Ḣ^{1/2}` smallness; not formalized) |
| `integrability_of_prodiSerrin` (Route 2, Prodi–Serrin endpoint `L^∞_t L^∞_x`) | proved from the named `PeriodicProdiSerrinCriterion ν` (classical; not formalized) plus a velocity bound up to the lifespan |
| `periodicBKMIntegrability_of_vorticityAPriori`, `clay_B_exact_of_vorticityAPriori` (Route 1, κ = 0 analogue of the tether) | proved from `PeriodicVorticityAPrioriBound ν` (**open**) |
| `riccati_barrier`, `periodicTstar_eq_top_of_smallH1`, `integrability_of_smallH1` (route (a): small H¹ data, `E' ≤ E(−α+βE²)`) | proved from `PeriodicEnstrophyRiccati ν α β` + `PeriodicH1BlowupCriterion ν` (classical, **not formalized**; coined names). Breaks when `β E₀² ≥ α` |
| `cubic_riccati_barrier`, `periodicVorticityAPrioriBound_of_tetherCubicRate`, `clay_B_exact_of_tetherCubicRate` (the author's `hDI`: `M' ≤ C M² − κ'' M³`) | proved from `PeriodicTetherCubicRate ν` (**open**; coined name). Not derived from the unmodified NS |
| `uniform_cubic_rate_false_of_scaling` | proved: abstract scaling step; a data-uniform cubic rate is contradictory (NS scaling covariance itself not formalized) |
| `integrability_of_directionCriterion`, `periodicBKMIntegrability_of_direction` (Def. 7.1, ½-Hölder direction) | proved from `PeriodicDirectionCriterion ν` (classical Beirão da Veiga–Berselli / Constantin–Fefferman, **not formalized**) + `PeriodicDirectionRegularity ν` (**open**) |
| `periodicEnstrophyIdentity` ($\mathbb{T}^3$ enstrophy/H¹ identity: continuity + `d/dt‖u‖²_{H¹} = rateOf 1 …`) | **proved, no hypotheses** (s = 1 case of the proved H^s identity) |
| `riccati_barrier_Ioo`, `periodicTstar_eq_top_of_smallH1_of_rate` (small zero-mean H¹ data ⇒ T* = ∞) | proved from the identity + `PeriodicEnstrophyRateBound ν α β` (Ladyzhenskaya/Poincaré trilinear bound, **not formalized**) + `PeriodicH1BlowupCriterion ν` (Leray, **not formalized**). The old `PeriodicEnstrophyRiccati` with α > 0 fails for small constant flows (conserved mean mode) |
| `young_absorb`, `visc_term_le_H2`, `periodicEnstrophyRateBound_of_trilinear`, `periodicTstar_eq_top_of_smallH1_of_trilinear` | proved: `PeriodicEnstrophyRateBound ν (2π²ν) (8K/(4π²ν)³)` follows from `PeriodicH1TrilinearBound K` (coined; Ladyzhenskaya-type `max(N,0)⁴ ≤ K‖u‖⁶_{H²}‖u‖⁶_{H¹}`, **not formalized**) + `PeriodicMeanConservation ν` (coined, true, **not formalized**). The viscous split, the Poincaré/H² bound and the Young absorption are proved. Small zero-mean H¹ ⇒ T* = ∞ still also needs `PeriodicH1BlowupCriterion ν` |
| `periodicMeanConservation`, `latticeSum_le`, `enn_agmon`, `lerayP_l1_le`, `nlField_enorm_le`, `enn_trilinear`, `periodicH1TrilinearBound`, `periodicTstar_eq_top_of_smallH1_ladyzhenskaya` | **proved**: `PeriodicMeanConservation ν` (unconditional) and `PeriodicH1TrilinearBound ladyK` with an explicit (unoptimized) constant `ladyK = 256·(8π)⁴·(4·24000²)·6⁶`, via a Fourier-side Agmon/Ladyzhenskaya-type `ℓ¹` interpolation, Young and Cauchy–Schwarz (not literally the L⁴ inequality). Classical credit: O. A. Ladyzhenskaya (2D inequality 1958; 3D in her 1961 monograph). Small zero-mean H¹ ⇒ T* = ∞ now depends **only** on the named `PeriodicH1BlowupCriterion ν` (Leray-type, **not formalized**). This is not a solution of the Clay problem |
| `tetherForm_zero`, `tetherGeometricControl_zero`, `tetherImpliesDirection_zero_iff` (headline: tether control ⇒ Def. 7.1 at κ = 0) | proved: at κ = 0 the control is vacuous, so the headline Prop **equals** the open `PeriodicDirectionRegularity ν` |
| `PeriodicBKMIntegrability`, `PeriodicGlobalLifespan`, `PeriodicVorticityAPrioriBound` | **not proved; open** (each equivalent to or stronger than the Clay core) |

Where Route 1 breaks: at κ = 0 there is no damping term. Enstrophy obeys only the superlinear
`E' ≤ C E³`, and the max-point (Danskin) bound gives `Y' ≲ Y² log(…)`. Neither yields a uniform
`‖ω‖_∞` bound, so the tethered-model ceiling argument does not carry over.

The equivalence shows that the remaining hypothesis is exactly global existence of the lifespan.
It is not a weaker technical leftover.

## Torus Sobolev foundation (`PeriodicNSContinuation/TorusSobolev.lean`)

`Hˢ(𝕋³)` for scalar `ℂ`-valued `L²` functions on `UnitAddTorus (Fin 3)`, defined by Fourier
weights `(1 + |k|²)ˢ`. Everything below is **proved**, with no hypotheses:

* `sobolevWeight_pos`, `sobolevWeight_mono` (monotone in `s`), `sobolevWeight_neg`.
* Norm facts: `sobolevNormSqSeq_nonneg`, `sobolevNormSqSeq_eq_zero_iff`, `sobolevNormSqSeq_smul`,
  closure under `+` and scalars (`MemSobolevSeq.add`, `MemSobolevSeq.smul`).
* `Hᵗ ⊆ Hˢ` for `s ≤ t` (`MemSobolevSeq.mono`, `sobolevNormSqSeq_mono`).
* `H⁰ = L²` by Mathlib's Parseval: `memSobolev_zero`, `sobolevNormSq_zero`
  (`‖f‖²_{H⁰} = ∫ ‖f‖²`), and `integral_sq_le_sobolevNormSq` for `s ≥ 0`.
* `summable_sobolevWeight_neg`: `∑_{k∈ℤ³} (1+|k|²)^{-s} < ∞` for `s > 3/2`.
* **Sobolev embedding** `sobolev_embedding_continuous`: for `s > 3/2`, every `f ∈ L² ∩ Hˢ` equals
  a.e. a continuous function, and its Fourier series converges to it uniformly.

Not yet done in this Sobolev-on-torus section: vector-valued fields, the triangle inequality for
the `Hˢ` norm, and some algebra/product estimates. Those gaps do **not** block local existence:
`PeriodicLocalExistence` is proved for `ν ≥ 0` by `periodicLocalExistence_of_nonneg`
(LocalExistenceProof.lean), independently of completing every item listed here.

## LocalExistence (concrete Galerkin link)

This package now depends on `torus-fourier-ns-lemmas` @ `ed0da95` (same Mathlib rev). The
uniform bound is no longer an arbitrary predicate. `GalerkinUniformBoundNS ν s u₀ T` says that,
for every `N`, a solution of the concrete truncated Leray-projected system
`TorusFourierNS.galerkinNSField N ν` exists on `[0,T]`, starts from the truncation of
`fourierCoeffVF u₀`, and has `H^s` norm `≤ M`, with `M` independent of `N`.

**Proved:**
- `periodicTstar_pos_of_solution`.
- `periodicLocalExistence_of_galerkin`: `PeriodicGalerkinUniformTime ν s` together with
  `PeriodicGalerkinLimit ν s` gives `PeriodicLocalExistence ν`.
- `periodicGalerkinUniformTime_of`: `PeriodicGalerkinUniformTime ν s` follows from
  `PeriodicDataHs s`, `TorusFourierNS.GalerkinTransportBound s C`,
  `GalerkinStructurePreserved ν` and `GalerkinContinuation ν s` (for `ν ≥ 0`, `C ≥ 0`). The time is
  explicit: `barrierTime C ‖û₀‖²_{H^s}`.
- `fourierCoeffVF_hermitian`: the Fourier coefficients of a real field are Hermitian.
- `galerkinStructurePreserved_of`: `GalerkinStructurePreserved ν` follows from `PeriodicDataDivFree`
  (it uses the proved preservation theorems `TorusFourierNS.galerkinNS_structure_Icc`).
- `periodicGalerkinUniformTime_of_gt`: for `ν ≥ 0` and **`s > 5/2`**, `PeriodicGalerkinUniformTime ν s`
  follows from `PeriodicDataHs s`, `PeriodicDataDivFree` and `GalerkinContinuation ν s` only. The
  transport bound is now proved (`TorusFourierNS.galerkinTransportBound_of_gt`, `s > 5/2`).

**Now proved (`PeriodicNSContinuation/FourierData.lean`):** `periodicDataHs s` (every real `s`),
`periodicDataDivFree`, `galerkinContinuation ν s`, hence
`periodicGalerkinUniformTime_of_gt' (hν : 0 ≤ ν) (hs : 5/2 < s) : PeriodicGalerkinUniformTime ν s`
with no named-Prop inputs. Method: integration by parts on the unit cell `[0,1]³`
(`cubeCoeff (∂_j g) k = 2πi k_j · cubeCoeff g k` for smooth `1`-periodic `g`), iterated
`(1 - Δ/4π²)`, the trivial bound `|ĝ(k)| ≤ sup |g|`, and the Galerkin continuation theorem
from `TorusFourierNS` (pin bumped to `878ce97`).

**NOT proved in this file (explicit named-Prop input):** `PeriodicGalerkinLimit` (compactness, passage to the
limit, smoothness, pressure). `GalerkinTransportBound` for `3/2 < s ≤ 5/2` is not covered here.
Local existence itself is nevertheless **proved** later: `periodicLocalExistence_of_nonneg`
discharges `PeriodicLocalExistence` for `ν ≥ 0` (LocalExistenceProof.lean). Clay is not solved:
the open step remains `PeriodicBKMIntegrability`.

Coined names in `FourierData`: `cubeCoeff`, `pdC`, `insertNth_one_eq`, `integral_pdC_eq_zero`,
`charK`, `cubeCoeff_eq`, `phaseCLM`, `phaseCLM_apply`, `charK_eq`, `charK_contDiff`,
`charK_hasFDerivAt`, `phaseCLM_single`, `charK_add_single`, `norm_charK`, `cubeCoeff_pdC`,
`compC`, `fourierCoeffVF_eq_cubeCoeff`, `equiv_symm_single`, `compC_contDiff`,
`compC_add_single`, `pdC_compC`, `periodicDataDivFree`, `SmoothPer`, `SmoothPer.pdC`,
`SmoothPer.continuous`, `helmOp`, `SmoothPer.helmOp`, `integrableOn_coeff`, `cubeCoeff_helmOp`,
`smoothPer_iterate_helmOp`, `cubeCoeff_iterate_helmOp`, `exists_bound_cubeCoeff`,
`summable_sobW_cubeCoeff`, `periodicDataHs`, `galerkinContinuation`,
`periodicGalerkinUniformTime_of_gt'`.

Coined names: `fourierCoeffVF`, `IsGalerkinSolutionOn`, `GalerkinUniformBoundNS`,
`PeriodicGalerkinUniformTime`, `PeriodicGalerkinLimit`, `PeriodicDataHs`,
`GalerkinStructurePreserved`, `GalerkinContinuation`, `PeriodicDataDivFree`,
`fourierCoeffVF_hermitian`, `galerkinStructurePreserved_of`, `periodicGalerkinUniformTime_of_gt`.

## GalerkinLimit (`GalerkinLimit.lean`, `GalerkinLimitProof.lean`)

`PeriodicGalerkinLimit ν s` is split into named sub-Props (all coined). The first two are now
**proved for `s > 2`**; the third is **NOT proved**:

* `GalerkinModeEquiLipschitz ν s`: each Fourier mode of the Galerkin solutions is Lipschitz in
  time, uniformly in `N`. This should follow from the ODE and the uniform `H^s` bound via a
  Cauchy–Schwarz bound on the truncated convolution and the mean value theorem.
* `GalerkinLimitEquation ν s`: the mode-wise limit satisfies the integrated full Fourier NS
  equation `a t = a 0 + ∫₀ᵗ fourierNSField ν (a τ)`.
* `FourierSolutionReconstruction ν s`: an `H^s`, Hermitian, divergence-free Fourier solution
  from smooth data yields smooth periodic `u`, `p` (`IsPeriodicSmoothSolutionOn`). This needs
  propagation of higher regularity and is not covered by a single `H^s` bound.

**Proved:**
* `exists_subseq_tendsto_of_equiLipschitz`: a diagonal Arzelà–Ascoli argument over rational times
  and countably many coordinates.
* `galerkinModeConvergence_of`: equi-Lipschitz implies `GalerkinModeConvergence`.
* Properties the limit inherits: `limit_initial`, `hermitian_of_tendsto`,
  `divergenceFree_of_tendsto`, and `hs_of_tendsto` (Fatou: `MemHsField s` and `hsNormField ≤ M`).
* `norm_extendG_le_of_hs`, `summable_hs_extendG`, `eventually_mem_modeBox`.
* `periodicGalerkinLimit_of` (from `GalerkinModeConvergence`, `GalerkinLimitEquation` and
  `FourierSolutionReconstruction`) and `periodicGalerkinLimit_of'` (from the equi-Lipschitz
  Prop instead).

**Proved for `s > 2` (`GalerkinLimitProof.lean`):**
* `galerkinModeEquiLipschitz (hs : 2 < s) : GalerkinModeEquiLipschitz ν s`.
* `galerkinLimitEquation (hs : 2 < s) : GalerkinLimitEquation ν s`.
* `periodicGalerkinLimit_of_reconstruction (hs : 2 < s) : FourierSolutionReconstruction ν s →
  PeriodicGalerkinLimit ν s`.
* Key estimate `norm_convTerm_le`: under the pointwise decay `‖a m l‖ ≤ M (1+|m|²)^{-s/2}`
  (implied by `hsNormField s ≤ M`), the convolution term is `≤ convConst s M k · (1+|m|²)^{-(s-1/2)}`
  (Peetre's inequality `bse_le`). That is summable in `m` exactly when `s > 2`, which is why the
  hypothesis appears. The Props as stated for all `s` are not claimed. The use case `s > 5/2` is covered.
* Supporting lemmas: `norm_lerayP_le`, `norm_fourierNSField_le` (uniform mode bound `lipC`),
  `galerkinNSField_eq` (inside the box the Galerkin field equals `fourierNSField` of `extendG u`),
  `galerkin_component`, and `tendsto_fourierNSField` (Tannery's theorem). The limit equation uses the
  FTC for each `N` and dominated convergence.

So the Galerkin-limit route in this file remains conditional on `FourierSolutionReconstruction` (for `s > 2`).
That does **not** leave `PeriodicLocalExistence` open: it is proved for `ν ≥ 0` by
`periodicLocalExistence_of_nonneg` (LocalExistenceProof.lean). Clay is not solved; the open
headline hypothesis is `PeriodicBKMIntegrability`.

Coined names: `fourierNSField`, `GalerkinModeConvergence`, `GalerkinLimitEquation`,
`FourierSolutionReconstruction`, `GalerkinModeEquiLipschitz`, `convTerm`, `PtBound`, `bse`,
`convConst`, `bseSum`, `lipC`, and every theorem listed above.

## Reconstruction (`PeriodicNSContinuation/Reconstruction.lean`)

`FourierSolutionReconstruction ν s` is split into three named sub-Props (all coined, **NOT proved**):

* `FourierHigherRegularity ν s`: an `H^s` Fourier solution (`IsFourierSolutionOn`) from smooth
  data is bounded in `H^{s'}` on `[0,T]` for every `s'`.
* `FourierSeriesVelocity ν`: for a solution bounded in every `H^{s'}` (`IsSmoothFourierSolutionOn`),
  the inverse Fourier series `seriesVelocity a` is jointly `C^∞` on `[0,T] × ℝ³`, divergence-free,
  and equals `u₀` at `t = 0`. That last part needs Fourier inversion for smooth periodic `u₀`.
* `PeriodicPressureRecovery ν`: `seriesPressure a`, with coefficients
  `p̂ = pressureCoeff k N̂ = -(k·N̂)/(2πi|k|²)`, is jointly `C^∞`, and the pair satisfies the
  momentum equation.

**Proved:**
* `fourierSolutionReconstruction_of`: the three Props imply `FourierSolutionReconstruction`.
* `periodicGalerkinLimit_of_subProps (hs : 2 < s)`: the three Props imply `PeriodicGalerkinLimit`.
* `seriesVelocity_periodic`, `seriesPressure_periodic` (via `phase_periodic` and `seriesC_periodic`):
  `ℤ³`-periodicity holds for any coefficients, so it is not an assumption.
* `conj_phase` and `conj_seriesC_of_hermitian`: Hermitian coefficients give a real series.
* `neg_lerayP_eq` and `fourierNSField_eq_pressure`:
  `fourierNSField ν a k i = -visc·a k i - N̂ k i - 2πi kᵢ p̂ k`. This is the Fourier-side form of
  `∂ₜu + (u·∇)u = νΔu - ∇p`, i.e. pressure recovery at the coefficient level.

So this reconstruction split remains conditional on those three Props (for `s > 2`).
`PeriodicLocalExistence` itself is **proved** for `ν ≥ 0` by `periodicLocalExistence_of_nonneg`
(LocalExistenceProof.lean). Clay is not solved; the open headline hypothesis is
`PeriodicBKMIntegrability`.

Coined names: `phase`, `seriesC`, `seriesVelocity`, `nonlinCoeff`, `pressureCoeff`, `seriesPressure`,
`IsFourierSolutionOn`, `IsSmoothFourierSolutionOn`, `FourierHigherRegularity`,
`FourierSeriesVelocity`, `PeriodicPressureRecovery`, and every theorem listed above.

## Fourier inversion (`PeriodicNSContinuation/FourierInversion.lean`)

**Proved:**
* `fourierCoeffVF_hasSum`: 3D Fourier inversion for smooth periodic data. If `u₀` is smooth and
  periodic, then for every `x` the series `Σ_k fourierCoeffVF u₀ k i · e^{2πi k·x}` converges
  (absolutely) to `u₀ x i`.
  The proof descends each component to `C(UnitAddTorus (Fin 3), ℂ)` (`torusCompC`) and identifies
  Mathlib's `mFourierCoeff` with `fourierCoeffVF` (`mFourierCoeff_torusCompC`). Absolute
  summability (`summable_norm_fourierCoeffVF`) comes from `periodicDataHs 2`. It then applies
  Mathlib's `hasSum_mFourier_series_apply_of_summable`.
* `seriesVelocity_zero`: if `a 0 = fourierCoeffVF u₀`, then `seriesVelocity a 0 = u₀`.
* `fourierSeriesVelocity_of`: `FourierSeriesVelocitySmooth ν → FourierSeriesVelocity ν`.
* `periodicGalerkinLimit_of_subProps' (hs : 2 < s)`: `FourierHigherRegularity`,
  `FourierSeriesVelocitySmooth` and `PeriodicPressureRecovery` imply `PeriodicGalerkinLimit`.

**NOT proved:**
* `FourierSeriesVelocitySmooth ν`: joint `C^∞` on `[0,T] × ℝ³` and zero divergence.
* `PeriodicPressureRecovery ν`.
* `FourierHigherRegularity ν s` (the tame `H^{s'}` estimate).

`PeriodicLocalExistence` is **proved** for `ν ≥ 0` by `periodicLocalExistence_of_nonneg`
(LocalExistenceProof.lean); the remaining open Props in this Fourier-inversion split are not
needed for that theorem. Clay is not solved; the open headline hypothesis is
`PeriodicBKMIntegrability`.

Coined names: `compR`, `torusMk`, `torusComp`, `torusCompC`, `mFourier_torusMk`, `norm_le_aux`,
`FourierSeriesVelocitySmooth`, and every theorem listed above.

## Higher regularity (`PeriodicNSContinuation/HigherRegularity.lean`)

This uses the tame Galerkin estimate now proved in torus-fourier-ns-lemmas (`TameTransport.lean`;
the dependency pin is bumped to `e63af4e`).

**Proved:**
* `hs_bound_of_galerkin (0 ≤ ν) (5/2 < s)`: a mode-wise limit of Galerkin solutions from smooth
  data, with the solutions Hermitian, divergence-free and uniformly bounded in `H^s`, is bounded in
  every `H^{s'}`. The proof applies Grönwall with the tame bound `‖·‖_{H^{s₀}}·‖·‖²_{H^r}` at
  `r = max s' 2`, then truncation monotonicity, then Fatou (`hs_of_tendsto`).
* `hsNormField_extendG_mono`: Galerkin `H^s` norms are monotone in `s`.
* `periodicGalerkinLimit_of_velocity_pressure (0 ≤ ν) (5/2 < s)`:
  `FourierSeriesVelocitySmooth ν → PeriodicPressureRecovery ν → PeriodicGalerkinLimit ν s`.
  Reconstruction is applied to the Galerkin subsequence limit that the proof builds, so its
  approximation data is available. No uniqueness statement is needed.

The earlier Prop `FourierGalerkinApproximation` (and `fourierHigherRegularity_of`,
`periodicGalerkinLimit_of_subProps''`) has been removed: it is no longer needed.

## Reconstruction of the smooth solution (`CoefSpace`, `TimeCurve`, `SpatialSeries`, `SeriesCalculus`, `PDE`, `SmoothReconstruction`)

**Proved, no hypothesis Props:** `periodicGalerkinLimit_of_nonneg (0 ≤ ν) (5/2 < s) :
PeriodicGalerkinLimit ν s`. The Galerkin limit inherits the equi-Lipschitz bound
(`galerkinModeEquiLipschitz`), so each mode is continuous in time (`modeContinuous_of_tendsto`).
Then the reconstruction below applies.

**Proved, given mode continuity (`ModeContinuous T a`):**
* `fourierSeriesVelocitySmooth_of_modeCont`: the conclusion of `FourierSeriesVelocitySmooth`
  (joint `C^∞` on `[0,T] × T3`, zero divergence).
* `periodicPressureRecovery_of_modeCont`: the conclusion of `PeriodicPressureRecovery` (joint
  `C^∞` pressure and the momentum equation).

Method: the weighted coefficients form a `C^∞` curve in an `ℓ¹` space (`CurveHyp.contDiffOn_infty`),
evaluated by a `C^N` linear evaluation map (`contDiff_evOp`). The derivatives of the series are
taken term by term, and the convective term is computed with a Cauchy product on `ℤ³`
(`seriesC_mul`, `seriesC_convective`).

**NOT proved:** `FourierSeriesVelocitySmooth ν` and `PeriodicPressureRecovery ν` *as stated*. Their
hypothesis `IsSmoothFourierSolutionOn` does not include mode continuity. The integral equation alone
does not force it, because a non-integrable integrand gives an interval integral of `0`. The theorem
`periodicGalerkinLimit_of_nonneg` avoids this gap.

## Local existence, proved (`PeriodicNSContinuation/LocalExistenceProof.lean`)

**Proved, with no hypothesis Props:** `periodicLocalExistence_of_nonneg (hν : 0 ≤ ν) : PeriodicLocalExistence ν`.
It combines `periodicGalerkinUniformTime_of_gt'` and `periodicGalerkinLimit_of_nonneg` at `s = 3`.
`PeriodicLocalExistence` does not quantify over `s`. Its solution notion is
`IsPeriodicSmoothSolutionOn` through `periodicTstar`, which is the notion used by `clay_B_exact_of_corrected_route'`.

**Conditional reduction:** `clay_B_exact_of_bkm` still takes `PeriodicBKMCriterion` as an
argument; that criterion is now **proved** unconditionally as `periodicBKMCriterion`
(BKMFinal.lean). The headline reduction `clay_B_exact_of_integrability` is therefore conditional
**only** on the open `PeriodicBKMIntegrability` (the Millennium content). **Clay is not solved.**

Coined names: `periodicLocalExistence_of_nonneg`, `clay_B_exact_of_bkm`.

Coined names (all new): `CoefL1`, `mkL1`, `mulOp`, `wt`, `unw`, `cterm`, `bilRaw`, `bilOp`,
`viscMul`, `viscOp`, `lerayLin`, `lerayOp`, `pressLin`, `pressOp`, `emb`, `nsOp`, `evk`,
`CurveHyp`, `coefCurve`, `coefField`, `lin`, `linS`, `coordB`, `evTerm`, `evOp`, `HS`,
`AllHsBound`, `reVec`, `vecS`, `ModeContinuous`. Every lemma and theorem in these six files also
has a coined name.

Coined names: `hsNormField_extendG_mono`, `hs_bound_of_galerkin`,
`periodicGalerkinLimit_of_velocity_pressure`.

## BKM criterion split (`PeriodicNSContinuation/Continuation.lean`)

**Proved, no hypothesis Props** (`0 ≤ ν`, `5/2 < s`):
- `periodicLocalSolution_quant`: local existence on `[0, barrierTime C Y]` whenever `‖û₀‖²_{H^s} ≤ Y`
  (time depends only on the `H^s` bound).
- `shift_sol` (time shift), `glue_sol` (gluing two overlapping solutions).
- `periodicHsBlowupAlternative : PeriodicHsBlowupAlternative ν s`: a maximal solution with finite
  `T*` cannot stay bounded in `H^s` on `[0, T*)`.

**Not proved (named Prop):** `PeriodicBKMHsControl ν s`: along a maximal solution with finite `T*`,
`∫₀^{T*} ‖ω‖_∞ < ∞` implies `sup_{[0,T*)} ‖u‖_{H^s} < ∞`. This is the classical BKM core
(tame `H^s` estimate + logarithmic Sobolev inequality), not formalized here.

**Conditional:** `periodicBKMCriterion_of_hsControl : PeriodicBKMHsControl ν s → PeriodicBKMCriterion ν`
and `clay_B_exact_of_hsControl : PeriodicBKMHsControl ν s → PeriodicBKMIntegrability ν → Clay_B_exact ν`.
`PeriodicBKMIntegrability` is **open**. **Clay is not solved.**

Coined names: `barrierTime_anti`, `barrierTime_pos`, `periodicLocalSolution_quant`, `shift_sol`,
`glueR`, `glue_contDiffOn`, `glue_deriv`, `glue_sol`, `PeriodicHsBlowupAlternative`,
`periodicHsBlowupAlternative`, `PeriodicBKMHsControl`, `periodicBKMCriterion_of_hsControl`,
`clay_B_exact_of_hsControl`.

## Splitting `PeriodicBKMHsControl` (`PeriodicNSContinuation/BKMGronwall.lean`)

**Proved, no hypothesis Props:** `gronwall_of_hasDerivAt` (differential Grönwall with a continuous coefficient).

**Hypotheses (named Props, NOT proved here; classical and true for suitable constants):**
- `PeriodicTameHsInequality ν s C`: along smooth solutions, `t ↦ ‖u‖²_{H^s}` is continuous and
  differentiable with `d/dt ‖u‖²_{H^s} ≤ C ‖∇u‖_∞ ‖u‖²_{H^s}` (Kato–Ponce commutator estimate).
- `PeriodicSupNormContinuity ν`: `t ↦ ‖∇u(t)‖_∞` and `t ↦ ‖ω(t)‖_∞` are continuous. **Now proved** (`periodicSupNormContinuity`, see below).
- `PeriodicLogSobolevBKM s K`: `‖∇v‖_∞ ≤ K (1 + ‖ω‖_∞ (1 + log (1 + ‖v‖²_{H^s})))` for smooth
  periodic divergence-free `v` (Brezis–Gallouet / BKM).

The constants `C`, `K` are explicit arguments. The Props are true for some `C(s)`, `K(s)` when
`s > 5/2`, but those constants are not computed here. The Props are not vacuous because smooth
solutions exist (`periodicLocalSolution_quant`).

**Proved from them:**
- `periodicGradHsControl`: from tame inequality + continuity, `∫₀^{T*} ‖∇u‖_∞ < ∞` bounds `‖u‖_{H^s}`.
- `periodicBKMHsControl_of_tame_log`: from all three, `PeriodicBKMHsControl ν s`.
- `clay_B_exact_of_tame_log`: from all three plus the **open** `PeriodicBKMIntegrability ν`.

**Clay is not solved.**

Coined names: `gradSupNorm`, `hsSq`, `PeriodicTameHsInequality`, `PeriodicSupNormContinuity`,
`PeriodicLogSobolevBKM`, `PeriodicGradHsControl`, `gronwall_of_hasDerivAt`, `periodicGradHsControl`,
`periodicBKMHsControl_of_tame_log`, `clay_B_exact_of_tame_log`, plus the helpers `sol_around`,
`hsNorm_le_of_hsSq_le`, `u_zero`, `integral_le_of_nonneg`, `gradSupNorm_nonneg`, `hsSq_nonneg`.

## BKM pieces (`PeriodicNSContinuation/BKMPieces.lean`)

**Proved, no hypothesis Props:**
- `supNorm_continuousOn`, `periodicSupNormContinuity ν`: sup norms of `∇u` and `ω` are continuous in time.
- `fourier_split_bound`: for `s > 3/2` and `∑ (1+|k|²)^s c_k² < ∞`,
  `∑|c_k| ≤ ∑_{|k|≤R}|c_k| + (∑_{|k|>R}(1+|k|²)^{-s})^{1/2} ‖c‖_{H^s}`.
- `tailWeight_tendsto_zero` (the tail weight tends to 0 as `R → ∞`) and `fourier_split_eps`
  (for each `ε > 0` there is an `R` that gives `ε‖c‖_{H^s}`).
  These are the first Fourier-side steps of Brezis–Gallouet. The explicit rate
  `tailWeight s R ≲ R^{3-2s}`, the low-frequency bound and the choice `R ~ ‖u‖_{H^s}^{1/(s-3/2)}` are
  **not** done. The 3D BKM inequality with `‖ω‖_∞` also needs a Calderón–Zygmund/Littlewood–Paley
  bound for the low-frequency part, which is not formalized.

**Hypotheses, with constants quantified existentially and depending only on `s`:**
`PeriodicTameHsBound s := ∃ C ≥ 0, ∀ ν, PeriodicTameHsInequality ν s C` and
`PeriodicLogSobolevBKMBound s := ∃ K ≥ 0, PeriodicLogSobolevBKM s K`. NOT proved.

**Proved from them:** `periodicGradHsControl_of_bound`, `periodicBKMHsControl_of_bounds`.
**Conditional:** `clay_B_exact_of_bounds` (also needs the **open** `PeriodicBKMIntegrability ν`).
**Clay is not solved.**

Coined names: `supNorm_continuousOn`, `curlOf`, `continuous_single'`, `continuous_curlOf`,
`directionalCoord_eq`, `curl_eq_curlOf`, `periodicSupNormContinuity`, `PeriodicTameHsBound`,
`PeriodicLogSobolevBKMBound`, `periodicGradHsControl_of_bound`, `periodicBKMHsControl_of_bounds`,
`clay_B_exact_of_bounds`, `modeSq`, `tailWeight`, `cs_tsum`, `fourier_split_bound`,
`tailWeight_tendsto_zero`, `fourier_split_eps`.

## Brezis–Gallouet log step and Kato–Ponce start (`PeriodicNSContinuation/BKMLog.lean`)

**Proved, no hypothesis Props:**
- `tailWeight_le_rpow`: for `3/2 < s' ≤ s` and `R > 0`,
  `tailWeight s R ≤ R^{-2(s-s')} ∑_k (1+|k|²)^{-s'}`. This gives the rate `R^{-2δ}` for every `δ < s - 3/2`.
  The sharp endpoint `R^{3-2s}` needs lattice-shell counting, which is **not** proved. It is not needed for the log.
- `fourier_split_log`: with `δ = s-s'`, `N = ‖c‖_{H^s}` and `R = (1+N)^{1/δ}`,
  `∑|c_k| ≤ ∑_{|k|≤R}|c_k| + (∑(1+|k|²)^{-s'})^{1/2}` and `log R = log(1+N)/δ`.
- `bkm_log_arith`: the remaining arithmetic. The bounds `g ≤ low + tail`, `low ≤ K(1+log R)ω`, `tail ≤ B` and the
  log choice of `R` give `g ≤ K'(1 + ω(1+log(1+N)))` with an explicit `K'`.
- `vpWeight` (tensor de la Vallée Poussin weight) and its lemmas `vpWeight_nonneg`, `vpWeight_le_one`, `vpWeight_eq_one`
  and `vpWeight_eq_zero`.
- Kato–Ponce, Fourier side (start): `sobW_add_le`, which says `(1+|a+b|²)^s ≤ 4^s((1+|a|²)^s+(1+|b|²)^s)` for `s ≥ 0`,
  and `conv_term_split`, the pointwise split of a weighted convolution term.

**New hypothesis (true, not formalized):** `PeriodicLowFreqVorticityBound`. It says there is a `K ≥ 0` such that for all
`R ≥ 2` and every smooth periodic divergence-free `v`, `sup_x ‖V_R ∇v(x)‖ ≤ K(1+log R)‖ω‖_∞`. Here `V_R` is the de la
Vallée Poussin low-pass operator. It holds classically: the tensor Fejér kernel is bounded in `L¹`, Biot–Savart makes
`∇v` a Calderón–Zygmund transform of `ω`, and `O(log R)` Littlewood–Paley blocks are each bounded in `L^∞` by `C‖ω‖_∞`.
It is not vacuous, because `R ≥ 2` and nonzero `v` are allowed. **It was not proved at this stage of the notes; it is now proved** by `periodicLowFreqVorticityBound` (LowFreqAssembly.lean).

**Not done:**
- Assembling `PeriodicLogSobolevBKMBound s` from these pieces. That needs the pointwise Fourier inversion
  `∇v = V_R∇v + (high-frequency part)`, with the high part bounded by `∑_{|k|_∞>R} |k||v̂_k|`.
- The full `PeriodicTameHsBound`: the commutator estimate and the energy identity in Fourier variables.
- `PeriodicBKMIntegrability` remains the **open** hypothesis. **Clay is not solved.**

Coined names: `modeSq_nonneg`, `tailWeight_le_rpow`, `fourier_split_log`, `vpWeight` (and its lemmas), `gradCoeff`,
`lowGrad`, `lowGradSup`, `PeriodicLowFreqVorticityBound`, `bkm_log_arith`, `modeSq_add_le`, `sobW_add_le`,
`conv_term_split`.

## BKM assembly (BKMAssembly.lean)

**Proved (no sorry, standard axioms only):**
- `periodicLogSobolevBKMBound_of_lowFreq`: for `s > 5/2`, `PeriodicLogSobolevBKMBound s` follows from the single hypothesis `PeriodicLowFreqVorticityBound`. Ingredients proved here: the Fourier series of `∂_j v_i` (`hasSum_grad`), the entrywise split into low frequencies plus tail (`entry_le`), the operator-norm-by-entries bound (`opNorm_le_entries`), the tail bound `≤ √tailWeight(s−1,R)·‖v‖_{H^s}` (`grad_tail_le`), and the choice `R = 2(1+‖v‖_{H^s})^{1/δ}`.
- `periodicBKMHsControl_of_tame_lowFreq`: `PeriodicBKMHsControl` from the tame hypothesis plus `PeriodicLowFreqVorticityBound`.
- Kato–Ponce split: `periodicTameHsInequality_of_fourier` derives `PeriodicTameHsInequality ν s C` from `PeriodicFourierHsEnergyIdentity ν s` and `PeriodicFourierCommutatorBound s C`. The viscous term is dropped by its sign (`visc_term_nonpos`). `periodicBKMHsControl_of_fourier_lowFreq` chains these.

**Still hypotheses (true classically, not proved here):**
- `PeriodicLowFreqVorticityBound` (low-frequency ‖∇u‖ ≲ (1+log R)‖ω‖_∞).
- `PeriodicFourierHsEnergyIdentity`: the Fourier coefficients of a classical solution satisfy `û' = fourierNSField ν û`, and the H^s norm differentiates termwise. The repo only has the reverse (reconstruction) direction.
- `PeriodicFourierCommutatorBound`: the commutator bound with ‖∇v‖_∞. The existing TorusFourierNS machinery (`weight_commutator_le`, `galerkinTameTransportBound_of_gt`) proves the tame bound in the H^{s₀}/Wiener norm, not in ‖∇v‖_∞. Closing that gap needs physical-space paraproducts.
- `PeriodicBKMIntegrability` remains open. **The Clay problem is not solved by this repository.**

Coined names: `ev`, `phase_shift`, `summable_mode_mul_coeff`, `norm_gradCoeff`, `hasSum_grad`, `abs_le_of_modeSq_le`, `lowGrad_eq`, `entry_le`, `opNorm_le_entries`, `grad_tail_le`, `lowGrad_norm_le`, `periodicLogSobolevBKMBound_of_lowFreq`, `periodicBKMHsControl_of_tame_lowFreq`, `nlField`, `fourierNSField_eq`, `rateOf`, `PeriodicFourierHsEnergyIdentity`, `PeriodicFourierCommutatorBound`, `visc_term_nonpos`, `periodicTameHsInequality_of_fourier`, `periodicBKMHsControl_of_fourier_lowFreq`.

## Energy identity reduction (HsEnergyIdentity.lean)

**Proved (no sorry, standard axioms only):**
- `fourierCoeffVF_continuousOn`: every Fourier coefficient of a classical solution is continuous in time on `[0, T']` (from joint smoothness, as a parametric integral over the compact unit cell).
- `hasDerivAt_normSq_complex`: `d/dt ‖z(t)‖² = 2 Re(conj z · z')`.
- `periodicFourierHsEnergyIdentity_of_coeff`: for every real `s`, `PeriodicFourierHsEnergyIdentity ν s` follows from two narrower hypotheses, `PeriodicFourierCoeffODE ν` and `PeriodicFourierCoeffDecay ν`. The termwise differentiation (`hasDerivAt_tsum_of_isPreconnected`), the summability of the rate, and the continuity of `t ↦ ‖u(t)‖²_{H^s}` are proved.
- `periodicBKMHsControl_of_coeff_lowFreq`: BKM `H^s` control from `PeriodicFourierCoeffODE`, `PeriodicFourierCoeffDecay`, `PeriodicFourierCommutatorBound` and `PeriodicLowFreqVorticityBound`.

**New hypotheses (they replace `PeriodicFourierHsEnergyIdentity`; both are now proved in CoeffODE.lean):**
- `PeriodicFourierCoeffODE ν`: on `(0, T')`, each coefficient satisfies `û' = fourierNSField ν û`. This needs differentiation under the integral, integration by parts for the Laplacian and pressure, the convolution formula for `(u·∇)u`, and the Leray projection.
- `PeriodicFourierCoeffDecay ν`: for every `r` there is one `B` with `‖û(t)_k‖, ‖fourierNSField ν û(t)_k‖ ≤ B⟨k⟩^{-2r}` for all `t ∈ [0, T']`. This needs `(1−Δ)^m` bounds for the jointly smooth `u` and `∂ₜu`.
- `PeriodicBKMIntegrability` remains open. **The Clay problem is not solved by this repository.**

Coined names: `hasDerivAt_normSq_complex`, `PeriodicFourierCoeffODE`, `PeriodicFourierCoeffDecay`, `fourierCoeffVF_continuousOn`, `hsSq_eq_tsum`, `summable_prod_fin3`, `sobW_mul_sobW`, `rate_term_le`, `sq_term_le`, `periodicFourierHsEnergyIdentity_of_coeff`, `periodicBKMHsControl_of_coeff_lowFreq`.

## Coefficient ODE and decay (CoeffODE.lean)

**Proved (no sorry, standard axioms only):**
- `periodicFourierCoeffODE ν : PeriodicFourierCoeffODE ν`. On `(0, T')` the Fourier coefficients of a classical periodic solution (with `f = 0`) satisfy `û' = fourierNSField ν û`. The proof differentiates under the integral (`hasDerivAt_coeff_time`), integrates by parts on the unit cell (`cubeCoeff_pdR`), writes the convective term as a convolution (`cubeCoeff_mul_series`, `convective_coeff`) and removes the pressure by the Leray step (`leray_solve`, `fourierNSField_eq_dtCoeff`).
- `periodicFourierCoeffDecay ν : PeriodicFourierCoeffDecay ν`. Both halves are proved:
  - the `û` half comes from `(1 − Δ/4π²)^m` bounds on the compact set `[0,T'] × cell` (`cubeCoeff_helmR`, `jreg_decay`);
  - the `fourierNSField` half applies the same bound to `∂ₜu` and identifies `fourierNSField ν û(t)` with the coefficients of `∂ₜu` on all of `[0,T']` (`dtCoeff_div` extends the divergence constraint to the endpoints by continuity).
- `periodicFourierHsEnergyIdentity ν s : PeriodicFourierHsEnergyIdentity ν s` is now **unconditional**.
- `periodicBKMHsControl_of_commutator_lowFreq` gives BKM `H^s` control, conditional only on `PeriodicFourierCommutatorBound` and `PeriodicLowFreqVorticityBound`.

**Status at this stage:** `PeriodicFourierCommutatorBound` and `PeriodicLowFreqVorticityBound` were still open here. `PeriodicLowFreqVorticityBound` is now proved (`periodicLowFreqVorticityBound`, LowFreqAssembly.lean). `PeriodicBKMIntegrability` remains open. **The Clay problem is not solved by this repository, and global regularity for unmodified 3D Navier–Stokes is not claimed.**

Coined names: `liftR`, `pdR`, `PerR`, `PerR.pdR`, `liftR_contDiff`, `liftR_add_single`, `pdC_liftR`, `cubeCoeff_pdR`, `compC_eq_liftR`, `fderiv_coord`, `laplacian_coord`, `convective_coord`, `pressureGradient_coord`, `phase_mul_charK`, `cubeCoeff_mul_series`, `hasDerivAt_coeff_time`, `integrableOn_cube_of_continuous`, `cubeCoeff_sub'`, `cubeCoeff_const_mul'`, `cubeCoeff_sum'`, `perR_coord`, `perR_of`, `PerR.continuous_liftR`, `cubeCoeff_dt_eq`, `norm_cubeCoeff_le`, `convective_coeff`, `leray_solve`, `dtCoeff`, `data_of_sol`, `fourierNSField_eq_dtCoeff`, `dtCoeff_div_Ioo`, `periodicFourierCoeffODE`, `dJ`, `helmR`, `helmJ`, `JReg`, `PerR.helmR`, `cubeCoeff_helmR`, `JReg.slice`, `pdR_slice`, `JReg.dJ`, `JReg.helm`, `helmR_slice`, `JReg.iterate`, `cubeCoeff_iterate_helmJ`, `jreg_decay`, `JReg.continuousOn_coeff`, `jreg_u`, `jreg_dt`, `dtCoeff_div`, `periodicFourierCoeffDecay`, `periodicFourierHsEnergyIdentity`, `periodicBKMHsControl_of_commutator_lowFreq`.

## Parseval (Parseval.lean)

**Proved (no sorry, standard axioms only):**
- `hasSum_prod_cubeCoeff` (Parseval's identity): for continuous `ℤ³`-periodic `f, g : ℝ³ → ℂ`, `Σ_k conj(f̂_k) ĝ_k = ∫_{[0,1]³} conj(f) g`. This is transferred from Mathlib's `hasSum_prod_mFourierCoeff` on `UnitAddTorus (Fin 3)`. It is the first step of the `s = 3` physical-space (Kato–Ponce / Gagliardo–Nirenberg) route to `PeriodicFourierCommutatorBound`.

Coined names, to be renamed later: `torusLift`, `torusLift_mk`, `continuous_torusLift`, `integral_torusLift`, `mFourierCoeff_torusLift`, `hasSum_prod_cubeCoeff` (modelled on Mathlib's `hasSum_prod_mFourierCoeff`).

## Physical-space commutator bound at s = 3 (PhysicalCommutator.lean)

**Proved (no sorry, standard axioms only):**
- `hasSum_rate_three`: for smooth periodic divergence-free `v`, the Fourier-side `H³` nonlinear rate is summable and equals `-2 Σ_i ∫_{[0,1]³} (1 - Δ/4π²)³ v_i · ((v·∇)v)_i`. The proof uses Parseval three times. The pressure (Leray gradient) part drops out because `k · v̂_k = 0`, and its summability is shown directly.
- `periodicFourierCommutatorBound_of_physical`: `PeriodicPhysicalCommutatorBound C → PeriodicFourierCommutatorBound 3 C`.
- `periodicBKMHsControl_of_physical_lowFreq`: `PeriodicPhysicalCommutatorBound C` (with `C ≥ 0`) together with `PeriodicLowFreqVorticityBound` gives `PeriodicBKMHsControl ν 3`.

**FLAG, coined Prop (now proved, see CommutatorAssembly.lean below):** `PeriodicPhysicalCommutatorBound C` says that `-2 Σ_i ∫ (1 - Δ/4π²)³ v_i · ((v·∇)v)_i ≤ C ‖∇v‖_∞ ‖v‖²_{H³}`. This is the classical `s = 3` Kato–Ponce / Gagliardo–Nirenberg energy estimate. It is a sufficient replacement for `PeriodicFourierCommutatorBound 3 C`, and the reduction is proved. It is discharged in CommutatorAssembly.lean.

Coined names, to be renamed later: `PeriodicPhysicalCommutatorBound`, `convR`, `hasSum_rate_three`, `periodicFourierCommutatorBound_of_physical`, `periodicBKMHsControl_of_physical_lowFreq`, `hasSum_mode_fin`, `perR_convR`, `cubeCoeff_convR`, `nlField_eq_convR`, `abs_mul_le_ksq`, `leray_grad_term_bound`, `hasSum_re_cubeCoeff`, `summable_sq_norm_cubeCoeff`, `PerR.add_int`, `PerR.liftR_int`, `PerR.iterate_helmR`, `cubeCoeff_iterate_helmR`.

## Kato–Ponce toolkit (KatoPonce.lean)

Work toward discharging `PeriodicPhysicalCommutatorBound`. (Completed in CommutatorAssembly.lean.)

**Proved (no sorry, standard axioms only):**
- Unit-cell calculus for smooth periodic scalar fields: closure of `PerR` under products, sums and scalar multiples; the Leibniz rule `pdR_mul`; linearity of `pdR`; Schwarz symmetry `pdR_comm`; `∫_{[0,1]³} ∂_j φ = 0` (`cellI_pdR`); and integration by parts (`cellI_ibp`).
- `gagliardoNirenberg_cell` (Gagliardo–Nirenberg): if `|g| ≤ M` then `∫ (∂_a g)⁴ ≤ 9 M² ∫ (∂_a ∂_a g)²`.

Coined names, to be renamed later: `cellI`, `PerR.cont`, `PerR.mul`, `PerR.add`, `PerR.const_mul`, `PerR.sum`, `integrableOn_cell`, `cellI_add`, `cellI_const_mul`, `cellI_neg`, `cellI_sum`, `cellI_mono`, `cellI_nonneg`, `cellI_pdR`, `pdR_mul`, `pdR_add`, `pdR_const_mul`, `pdR_sum`, `pdR_comm`, `cellI_ibp`, `cellI_le_two`, `gagliardoNirenberg_cell`, `cellI_ibp'`, `cellI_sq_mul_abs_le`, `bddAbove_norm_fderiv`, `abs_pdR_coord_le`, `DL`, `PerR.DL`, `DL_append`, `DL_pdR`, `pdR_listSum`, `splits`, `splits_length`, `mem_splits`, `splits_eq`, `DL_mul`, `DL_sum`, `toL`, `exists_toL`, `toL_length`, `physQ`, `le_physQ`, `physQ_nonneg`, `abs_cellI_le`, `lower_term_bound`, `top_term_zero`.

Further proved pieces (KatoPonce.lean): Leibniz rule `DL_mul` for iterated derivatives `DL`; `physQ v` (sum of squared cell integrals of all derivatives of order ≤ 3 of the components); `lower_term_bound` (each lower-order Leibniz term of order-3 commutator is ≤ 5·‖∇v‖∞·physQ, via Gagliardo–Nirenberg); `top_term_zero` (the top-order term vanishes by div v = 0). See below for the assembly.

## Discharging the s = 3 commutator bound (CommutatorAssembly.lean)

All proved; axioms only propext, Classical.choice, Quot.sound.

- `cellI_iterate_helmR`: `∫ (1 - Δ/4π²)ⁿφ · χ` expands as `wordSum n` over derivative words, by repeated integration by parts.
- `word_bound`: for each word `L` of length ≤ 3, `|Σ_i ∫ ∂^L v_i · ∂^L ((v·∇)v)_i| ≤ 315 ‖∇v‖_∞ physQ v`.
- `sum_cellI_helm_three`: `Σ_i ∫ (1 - Δ/4π²)³v_i · v_i = hsSq 3 v` (Parseval).
- `physQ_le_hsSq`: `physQ v ≤ 64 (4π²)³ hsSq 3 v`.
- `periodicPhysicalCommutatorBound`: `PeriodicPhysicalCommutatorBound (2·64·315·64·(4π²)³)`.
- `exists_periodicPhysicalCommutatorBound`: `∃ C, 0 ≤ C ∧ PeriodicPhysicalCommutatorBound C`.
- `periodicBKMHsControl_three_of_lowFreq`: `PeriodicLowFreqVorticityBound → PeriodicBKMHsControl ν 3`. **Conditional only on `PeriodicLowFreqVorticityBound`** as stated here; that Prop is now proved (`periodicLowFreqVorticityBound`), and `periodicBKMHsControl_three` is the unconditional form.

Nothing here proves `PeriodicBKMIntegrability`, the Clay problem, or global regularity of Navier–Stokes.

Coined names, to be renamed later: `pdR_helmR`, `DL_helmR`, `cellI_helmR_mul`, `wordSum`, `cellI_iterate_helmR`, `wordSum_sum`, `helm_const_le_one`, `helm_const_pos`, `abs_wordSum_le`, `wordSum_nonneg`, `le_wordSum`, `cellI_listSum`, `abs_listSum_le`, `word_bound`, `sum_cellI_helm_three`, `physQ_le_hsSq`, `periodicPhysicalCommutatorBound`, `exists_periodicPhysicalCommutatorBound`, `periodicBKMHsControl_three_of_lowFreq`.

## Toward `PeriodicLowFreqVorticityBound` (LowFreqKernel.lean)

At the start of this section `PeriodicLowFreqVorticityBound` was an unproved hypothesis. It is a true classical estimate, not a false one, and it is not weakened here. It is now proved by `periodicLowFreqVorticityBound` (LowFreqAssembly.lean, step 4 below). Proved so far:

- `multiplier_eq_conv`: a finitely supported Fourier multiplier applied to `cubeCoeff g` equals convolution of `g` with the trigonometric polynomial `multKernel S m` over the unit cell.
- `norm_multiplier_le`: `L¹ * L^∞` (Young) bound. If `‖g‖ ≤ B` on the cell, the output at `x` is at most `B · ∫_{[0,1]³} ‖K(x−y)‖ dy`.
- `gradCoeff_eq_vort` (BiotSavartCoeff.lean): Fourier-side Biot–Savart. For `k ≠ 0`, `gradCoeff v k i j = −k_j (k × ω̂_k)_i / |k|²`; `gradCoeff_zero` handles `k = 0`.
- `integral_normSq_multKernel` (CellParseval.lean): Parseval for trigonometric polynomials on `[0,1]³`, built on the orthogonality lemma `integral_charE_mul_conj`.
- KernelWeighted.lean (step 2 foundations): `cell_weighted_L1` gives `∫‖K‖ ≤ (∫W⁻²)^{1/2}(∫‖WK‖²)^{1/2}` for any continuous `W ≥ 1`. `cellWeight_mul_multKernel` shows that multiplying by `W_A = 1 + A Σ_l |e(z_l)−1|²` maps coefficients `c` to `c − A·secDiffSum c`. `integral_normSq_multKernel_sub` is translated Parseval.
- WeightIntegral.lean: `integral_cellWeight_inv_sq_le` gives `∫ W_A(x−y)⁻² dy ≤ 8 A^{-3/2}` for `A ≥ 1`, via AM–GM and `sin(πt) ≥ 2t`. It combines into the block bound `integral_norm_multKernel_sub_le`: `∫_y |K_c(x−y)| ≤ √(8A^{-3/2}) · ‖c − A·secDiffSum c‖_{ℓ²}`. What remains for step 2 is the coefficient estimate `|c − 4^s Δc| ≲ 1` on `O(8^s)` modes for smooth dyadic cutoffs.
- DyadicBlock.lean: the dyadic profile `blockF j b ξ = (ξ_j ξ_b/|ξ|²)(χ(|ξ|²/4) − χ(|ξ|²))` is shown to be `C²` with compact support and `|blockF| ≤ 1`. The generic lemma `exists_secondDiff_bound` gives second differences of size `O(h²)` for such functions, which is the discrete Taylor input for `|c − 4^s Δc| ≲ 1`. Building on these, `exists_blockC_coeff_bound` proves `|c_k − 4^s Δc_k| ≤ B` uniformly in `s`, and `exists_blockC_L1_bound` proves that the kernels of the blocks `blockC j b s` (supported in `|k|∞ ≤ 3·2^s`, by `boxSupp_blockC`) have `L¹` norm bounded uniformly in `s`. `sum_blockC` telescopes: `Σ_{s<S} blockC = q(k)(χ(|k|²/4^S) − χ(|k|²))` with `q = k_jk_b/|k|²`. This completes step 2.
- VPKernel.lean: step 3. `exists_vp_L1_bound` proves $\int_{\mathbb{T}^3} |K_{\mathrm{vpWeight}\,R}(x-y)|\,dy \le C$ uniformly in `R ≥ 2` and `x`. The proof uses the complex first-difference weight `w_l = 1 + R(e(z_l) − 1)` with `|w_l|² = 1 + 4R(R−1)sin²(πz_l)` (`normSq_wFac`) and the tensor structure of `vpWeight` (`fdOp_tens`). The coefficients of `∏ w_l · K` are bounded by 8 because the 1-D factor is `1/R`-Lipschitz (`vpφ_lip`). Cauchy–Schwarz with Parseval then closes the bound (`integral_norm_multKernel_fd_le`).
- LowFreqAssembly.lean: step 4. `periodicLowFreqVorticityBound` **proves `PeriodicLowFreqVorticityBound`** (0 sorry; axioms propext, Classical.choice, Quot.sound). The proof writes `∂̂_j v_i = q_{j,i+2} ω̂_{i+1} − q_{j,i+1} ω̂_{i+2}` with `q_{jb} = k_j k_b/|k|²` (`gradCoeff_eq_qC`) and splits `q = qLow + Σ_{s<S} blockC s` on the de la Vallée Poussin box, with `S = ⌈log₂ R⌉ + 3 ≤ 4(1 + log R)` (`qC_split`). Each piece goes through a two-stage `L^∞` bound, first the block kernel and then the vP kernel (`norm_two_stage_le`, via `cubeCoeff_trig`), giving `exists_qvp_bound`. This is only the low-frequency BKM step. It does not touch `PeriodicBKMIntegrability` and says nothing about the Clay problem.

Steps 2–4 are done (`DyadicBlock.lean`, `VPKernel.lean`, `LowFreqAssembly.lean`).

- BKMFinal.lean: unconditional corollaries. `periodicBKMHsControl_three (ν) : PeriodicBKMHsControl ν 3` and `periodicBKMCriterion (ν) : PeriodicBKMCriterion ν` take no hypothesis Props. `clay_B_exact_of_integrability (ν) (hint : PeriodicBKMIntegrability ν) : Clay_B_exact ν` is conditional **only** on the open `PeriodicBKMIntegrability`. The older conditional theorems are kept.

Coined names, to be renamed later: `charE`, `multKernel`, `continuous_charE`, `continuous_multKernel`, `charE_sub`, `multiplier_eq_conv`, `norm_multiplier_le`, `crossC`, `vortCoeff`, `vort_comp`, `vortCoeff_eq`, `gradCoeff_eq_vort`, `gradCoeff_zero`, `integral_exp_int`, `charE_eq_prod`, `volume_restrict_cell`, `integral_charE`, `charE_mul_conj`, `integral_charE_mul_conj`, `integral_normSq_multKernel`, `memLp_two_cell`, `cell_cauchySchwarz`, `cell_weighted_L1`, `charE_mul_multKernel`, `modeBox`, `mem_modeBox`, `card_modeBox`, `BoxSupp`, `multKernel_mono`, `unitMode`, `boxSupp_shift`, `charE_mul_multKernel_box`, `abs_unitMode`, `multKernel_add`, `multKernel_smul`, `normSq_charE_sub_one`, `secDiffSum`, `cellWeight`, `continuous_cellWeight`, `one_le_cellWeight`, `cellWeight_mul_multKernel`, `norm_charE`, `multKernel_sub_eq_conj`, `integral_normSq_multKernel_sub`, `integral_rpow_weight_le`, `sinWeight`, `continuous_sinWeight`, `sinWeight_periodic`, `sinWeight_neg`, `sinWeight_le`, `integral_sinWeight_le`, `normSq_charE_unit_sub_one`, `cellWeight_inv_sq_le`, `integral_cellWeight_inv_sq_le`, `integral_norm_multKernel_sub_le`, `exists_secondDiff_bound`, `sqn`, `cutχ`, `blockF`, `cutχ_one`, `cutχ_zero`, `cutχ_mem`, `contDiff_cutχ`, `contDiff_sqn`, `sqn_nonneg`, `sq_le_sqn`, `blockF_eq_zero_of_ge`, `blockF_eq_zero_of_le`, `contDiff_blockF`, `hasCompactSupport_blockF`, `abs_blockF_le`, `blockC`, `boxSupp_blockC`, `scaled_shift`, `exists_blockC_coeff_bound`, `rpow_four_pow`, `exists_blockC_L1_bound`, `modeR`, `blockC_eq`, `sum_blockC`, `vpφ`, `vpWeight_eq_prod`, `vpφ_mem`, `vpφ_lip`, `tens`, `fdOp`, `fd1`, `fdOp_tens`, `wFac`, `boxSupp_fdOp`, `wFac_mul_multKernel`, `normSq_one_add_mul`, `normSq_wFac`, `one_le_norm_wFac`, `continuous_wFac`, `integral_prod_sinWeight_le`, `fdWeight`, `fdWeight_inv_sq_le`, `integral_norm_multKernel_fd_le`, `vpC_eq_tens`, `boxSupp_vp`, `norm_fd1_vp_le`, `rpow_aux`, `exists_vp_L1_bound`, `charE_mul_charE`, `exp_neg_eq_charE`, `cubeCoeff_trig`, `integral_norm_multKernel_le_sum`, `norm_two_stage_le`, `qC`, `qLow`, `qC_split`, `boxSupp_qLow`, `sqn_le_of_mem`, `exists_qvp_bound`, `vort_coord_eq`, `abs_vort_coord_le`, `bddAbove_norm_vorticity`, `continuous_vort_coord`, `norm_vort_coord_le`, `gradCoeff_eq_qC`, `periodicLowFreqVorticityBound`, `periodicBKMHsControl_three`, `periodicBKMCriterion`, `clay_B_exact_of_integrability`.

- DirectionCriterion.lean (direction-of-vorticity criterion, after Constantin–Fefferman 1993, Indiana Univ. Math. J. 42, and Beirão da Veiga–Berselli 2002; classical results credited, not re-derived): `exp_gronwall_Ioo` (linear Grönwall, proved); `periodicDirectionCriterion_of_growth` **proves `PeriodicDirectionCriterion`** from the unconditional enstrophy identity plus two named open Props, `PeriodicDirectionEnstrophyGrowth` (coined; packages the CF geometric depletion of the Biot–Savart strain kernel and the BdV–B ½-Hölder interpolation, in a constant-rate form) and `PeriodicH1BlowupCriterion` (Leray 1934); `periodicBKMIntegrability_of_directionGrowth` adds the open `PeriodicDirectionRegularity` (plain NS, no tether term), which remains the Clay core.
- BendingRate.lean (hidden orthogonal property + classical-step breakdown). **Proved:** `hasDerivAt_normalize`, `hasDerivAt_vortDir_lagrangian` (Dt/Dt = (I−t⊗t)St + ν|ω|⁻¹(I−t⊗t)Δω along any curve with Dω/Dt = Sω + νΔω), `inner_perpPart`/`inner_vortDir_orthogonalStrain` (orthogonal strain invisible to t·St), `abs_cfDepletion_le`, `cfDepletion_self`, `cfDepletion_le_of_holder` (algebraic Constantin–Fefferman depletion ≤ |b−a| ≤ K|x−y|^{1/2}), `gronwall_integrating_factor` (g = G′ ∈ L¹ Grönwall), `periodicDirectionEnstrophyGrowthL1_of_growth`, `periodicDirectionCriterion_of_growthL1`, `periodicDirectionRegularity_of_bending`, `periodicBKMIntegrability_of_bending` (conditional). **Open (named Props):** `PeriodicBendingRateHiddenProperty` = `PeriodicOrthogonalStrainControl` ∧ `OrthogonalStrainToDirectionHolder` (coined; new formulation dated Oct 31 2026; precursors, geometric only and making no regularity claims: May 17/21 2026 Drive notes (Π_u orthogonal to u; "invisible to the dynamics generated by H") and Aug 10 2026 notes *The Frohmanian Symplectic Tether* (B_anti via û×(·); B_sym = −κ∫… with Π_u the pointwise projection perpendicular to local velocity)), `PeriodicDirectionEnstrophyGrowthL1` (CF Biot–Savart representation + BdV–B interpolation, not formalized).
- ClassicalSteps.lean. **Proved:** `hsSq_bounded_of_rate`, `periodicH1BlowupCriterion_of_smoothing` (Leray's criterion from `PeriodicH2SmoothingRate` + `PeriodicH3SmoothingRate` and the proved H³ blow-up alternative), `periodicDirectionEnstrophyGrowthL1_of_holderStretching`, `periodicBKMIntegrability_of_classical_bending` (conditional). **Open (named Props):** `PeriodicH2SmoothingRate`, `PeriodicH3SmoothingRate` (classical parabolic smoothing), `PeriodicHolderStretchingEstimate` (CF Biot–Savart stretching on $\mathbb{T}^3$ + BdV–B), `PeriodicEnstrophyTimeIntegrable` (energy equality).

## Energy equality and smoothing check (`PeriodicNSContinuation/EnergyEquality.lean`, Oct 31 2026)

All names below are coined.

- **Proved:** `energy_hasDerivAt` (energy equality d/dt ‖u‖²_{L²} = −8π²ν(‖u‖²_{H¹} − ‖u‖²_{L²}) on (0, T*)) and `periodicEnstrophyTimeIntegrable_of_cancellation`, which discharges `PeriodicEnstrophyTimeIntegrable` from `PeriodicNonlinearEnergyCancellation`.
- **Proved:** `periodicH1BlowupCriterion_of_smoothingStd`, which gives Leray's criterion from `PeriodicH2SmoothingRateStd`, `PeriodicH2RootTimeIntegrable` and `PeriodicH3SmoothingRate`. **Proved (conditional):** `periodicBKMIntegrability_of_classical_bending_std`.
- **Proved (EnergyCancellation.lean, no hypothesis Props):** `periodicNonlinearEnergyCancellation`, the Fourier form of ⟨(u·∇)u, u⟩ = 0 (Leray 1934; Temam 1977, Ch. II, Lemma 1.3), and hence `periodicEnstrophyTimeIntegrable` (`PeriodicEnstrophyTimeIntegrable` unconditionally).
- **Open (named Props, each a single classical estimate with citation):**
  - `PeriodicH2SmoothingRateStd` and `PeriodicH2RootTimeIntegrable`: the standard 3D H² estimate and ∫‖u‖_{H²} < ∞ under bounded enstrophy (Temam 1995, §4; Robinson–Rodrigo–Sadowski 2016, Ch. 6–7).
  - `PeriodicH3SmoothingRate`.
- **Mismatch reported:** the older `PeriodicH2SmoothingRate` (rate linear in ‖u‖²_{H²} with an H¹-only coefficient) is stronger than the standard estimate. The standard coefficient has an extra factor ‖u‖_{H²}. The older Prop is not known to hold, so it is kept but marked, and the Std pair replaces it. `PeriodicH3SmoothingRate` matches the standard estimate with m = 1.


## Unconditional forms of theorems that cited proved Props (`PeriodicNSContinuation/UnconditionalRelease.lean`)

Three named Props used as hypotheses are proved in this repository, and the headline consequences that cite them were already unconditional before this note:

* `periodicNonlinearEnergyCancellation : PeriodicNonlinearEnergyCancellation` (EnergyCancellation.lean). Already unconditional from it: `periodicEnstrophyTimeIntegrable`.
* `periodicDataDivFree : PeriodicDataDivFree` (FourierData.lean). Already unconditional from it: `periodicGalerkinUniformTime_of_gt'`.
* `periodicLowFreqVorticityBound : PeriodicLowFreqVorticityBound` (LowFreqAssembly.lean). Already unconditional from it: `periodicBKMHsControl_three` and `periodicBKMCriterion` (BKMFinal.lean).

The intermediate theorems below still take the proved Prop as an explicit hypothesis. `UnconditionalRelease.lean` adds the same conclusions with that hypothesis discharged by the existing proof. The original conditional statements and the locked claim are unchanged.

* `energy_hasDerivAt_unconditional` : the conclusion of `energy_hasDerivAt`, with `PeriodicNonlinearEnergyCancellation` supplied by `periodicNonlinearEnergyCancellation`.
* `galerkinStructurePreserved (ν) : GalerkinStructurePreserved ν` : the conclusion of `galerkinStructurePreserved_of`, with `PeriodicDataDivFree` supplied by `periodicDataDivFree`.
* `periodicLogSobolevBKMBound {s} (hs : 5 / 2 < s) : PeriodicLogSobolevBKMBound s` : the conclusion of `periodicLogSobolevBKMBound_of_lowFreq`, with `PeriodicLowFreqVorticityBound` supplied by `periodicLowFreqVorticityBound`.

Statement (B) (`Clay_B_exact ν`) remains conditional on the open `PeriodicBKMIntegrability ν` (`clay_B_exact_of_integrability`). This does not prove Statement (B) or the Clay problem.

## Copyright, license and scope

Copyright 2026 Benjamin Stanley Frohman (ORCID [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)). Licensed under the Apache License, Version 2.0; see `LICENSE` and `NOTICE`.

Build recheck (Nov 1, 2026, fresh clone of `b21e996`): `lake build` passes (8350 jobs), 0 sorry, and the 383 audited declarations in `AxiomAudit.lean` use only propext, Classical.choice and Quot.sound. The four classical Props `PeriodicH2SmoothingRateStd`, `PeriodicH2RootTimeIntegrable`, `PeriodicH3SmoothingRate` (Temam 1995 §4; Robinson–Rodrigo–Sadowski 2016 Ch. 6–7) and `PeriodicHolderStretchingEstimate` (Constantin–Fefferman 1993; Beirão da Veiga–Berselli 2002) were reviewed again and remain single cited open Props: each needs commutator and Sobolev product estimates for Fourier series on $\mathbb{T}^3$ that are not yet formalized here.

Hidden-property tests (Nov 1, 2026, `BendingRateTests.lean`). `PeriodicBendingRateHiddenProperty ν` says: for every smooth periodic datum whose maximal solution has a finite lifespan $T^*=T$, (A) the orthogonal strain $(I-\tau\otimes\tau)S\tau$, $\tau=\omega/|\omega|$, is bounded on $\{|\omega|\ge\Lambda\}\times[0,T)$, and (B) such a bound forces $\tfrac12$-Hölder continuity of $\tau$ on $\{|\omega|\ge\Omega\}\times[0,T)$. Proved: planar (2D) fields on $\mathbb{T}^3$ have zero orthogonal strain (`orthogonalStrain_planar`); if no datum has finite lifespan the property holds vacuously (`bendingRateHiddenProperty_of_noFiniteLifespan`); (B) follows from `PeriodicDirectionRegularity` alone (`orthogonalStrainToDirectionHolder_of_directionRegularity`). Assessment: the property only constrains hypothetical blow-up solutions, so no explicit global flow (shear, Beltrami/ABC, 2D) can test or refute it; combined with the proved chain it implies `PeriodicBKMIntegrability`, so it is as hard as the Clay core. It is not a classical result and is not proved here. Coined names: `e3v`, `fderiv_apply_e3_of_inv`, `IsPlanarField`, `strainAt_e3_planar`, `vorticity_planar`, `orthogonalStrain_planar`, `bendingRateHiddenProperty_of_noFiniteLifespan`, `orthogonalStrainToDirectionHolder_of_directionRegularity`.

Part (A) attack (Nov 1, 2026, `DirectionEvolution.lean`). Proved from the repository's definitions of `curl` and `fderiv`: the rotation part of $\nabla u$ kills $\omega$, so $(\omega\cdot\nabla)u = S\omega$ (`fderiv_vorticity_eq_strain`); along a trajectory with $D\omega/Dt=(\omega\cdot\nabla)u+\nu L$ and $\omega\ne0$, the direction $\tau=\omega/|\omega|$ satisfies $D\tau/Dt=(I-\tau\otimes\tau)S\tau+\nu|\omega|^{-1}(I-\tau\otimes\tau)L$ (`hasDerivAt_vortDir_NS`) and $D|\omega|/Dt=\alpha|\omega|+\nu\,\tau\cdot L$ with $\alpha=\tau\cdot S\tau$ (`hasDerivAt_norm_vorticity_lagrangian`); $|S\tau|^2=|(I-\tau\otimes\tau)S\tau|^2+\alpha^2$ (`norm_strain_sq_split`); $|(I-\tau\otimes\tau)S\tau|\le\|\nabla u\|$ (`norm_orthogonalStrain_le`). The vorticity equation along particle paths is a hypothesis of `hasDerivAt_vortDir_NS`, not derived from `navier_stokes_eq`. The only conditional bound, `orthogonalStrainBounded_of_gradientBounded` from `GradientBoundedUpTo` ($\sup_{[0,T)}\|\nabla u\|_\infty<\infty$), has a hypothesis strictly stronger than BKM, so it does not advance (A). The Biot–Savart (Constantin) representation of $S$ on $\mathbb{T}^3$ is not formalized. No progress on (A) itself. Coined names: `real_inner_scalar`, `matEntry`, `apply_coord`, `adjoint_coord`, `directionalCoord_eq_matEntry`, `curlOfMat`, `apply_curlOfMat_eq_adjoint`, `vorticity_eq_curlOfMat`, `fderiv_vorticity_eq_strain`, `fderiv_vortDir_eq_strain`, `stretchRate`, `norm_strain_sq_split`, `norm_orthogonalStrain_le`, `hasDerivAt_norm_vorticity_lagrangian`, `hasDerivAt_vortDir_NS`, `GradientBoundedUpTo`, `orthogonalStrainBounded_of_gradientBounded`.

Biot–Savart route (Nov 1, 2026, `BiotSavartStrain.lean`). For smooth periodic divergence-free data on $\mathbb{T}^3$ and $k\ne0$, with unit-cell Fourier coefficients: $\hat u(k)=\dfrac{i\,k\times\hat\omega(k)}{2\pi|k|^2}$ (`fourierCoeffVF_eq_biotSavart`), $\hat S(k)=-\dfrac{k\otimes(k\times\hat\omega(k))+(k\times\hat\omega(k))\otimes k}{2|k|^2}$ (`strainCoeff_eq_symbol`), $k\cdot\hat\omega(k)=0$ (`vortCoeff_div`), and $\hat S(k)\tau=-\dfrac{(k\cdot\tau)\,k\times\hat\omega+k\,\big((k\times\hat\omega)\cdot\tau\big)}{2|k|^2}$ (`symApply_eq`). Aligned-mode vanishing: if $\hat\omega(k)=c\,\tau$ then $\hat S(k)\tau=0$, both stretching and bending (`strainCoeff_apply_aligned`), because $k\cdot\hat\omega=0$ forces $k\cdot\tau=0$; the stretching part $\tau\cdot\hat S(k)(c\tau)\tau=0$ holds even without that (`stretch_symApply_parallel`). Misaligned modes do bend: $k=e_1$, $\hat\omega=e_3$, $\tau=e_2$ gives $(\hat S\tau)_1=\tfrac12$ (`symApply_misaligned_example`). This is the mode-by-mode Fourier analogue of Constantin's observation; it does not control the sum over modes, gives no bound on $(I-\tau\otimes\tau)S\tau$ near $T^*$, and so does not bring part (A) closer. The vorticity equation was not derived from `navier_stokes_eq`. Coined names: `ksq_ne_zero_of_ne`, `fourierCoeffVF_eq_biotSavart`, `strainCoeff`, `strainSymW`, `strainCoeff_eq_symbol`, `vortCoeff_div`, `symApply`, `symApply_eq`, `symApply_aligned`, `stretch_symApply_parallel`, `strainCoeff_apply_aligned`, `symApply_misaligned_example`.

## Constantin's kernel for the bending vector (Frohmanian Tether Hypothesis route)

Module `PeriodicNSContinuation/ConstantinKernel.lean`. Constantin (1994) writes the Biot–Savart strain as $S(x)=\mathrm{PV}\!\int \sigma(\hat y)[\omega(x+y)]\,\frac{dy}{|y|^3}$. Applied to $\tau=\omega/|\omega|$ at $x$, with $\xi=\tau(x+y)$, this gives (up to $3/8\pi$) the kernel $\sigma(\hat y)[\xi]\tau=(\hat y\cdot\tau)(\hat y\times\xi)+((\hat y\times\xi)\cdot\tau)\,\hat y$ (`csKernel`). The bending kernel is $(I-\tau\otimes\tau)\sigma(\hat y)[\xi]\tau$ (`bendKernel`). Everything proved here is pointwise kernel algebra on $\mathbb{R}^3$:

- Stretching: $\tau\cdot\sigma(\hat y)[\xi]\tau = 2(\hat y\cdot\tau)\det(\hat y,\xi,\tau)$. This vanishes when $\xi=\tau$, and $|\cdot|\le 2|\xi\times\tau| = 2\sin\angle(\tau,\xi)$ (`stretch_csKernel`, `stretch_csKernel_aligned`, `abs_stretch_csKernel_le`).
- **The bending kernel does not vanish for aligned directions:** $(I-\tau\otimes\tau)\sigma(\hat y)[\tau]\tau=(\hat y\cdot\tau)(\hat y\times\tau)$ (`bendKernel_aligned`). What is true is the split $\mathrm{bend}(\hat y,\tau,\xi)=\cos\angle(\tau,\xi)\,(\hat y\cdot\tau)(\hat y\times\tau)+R$, where $|R|\le 2\,|(I-\tau\otimes\tau)\xi| = 2\sin\angle(\tau,\xi)$ (`bendKernel_split`, `norm_bendKernel_perp_le`, `norm_perpPart_sq`). There is also the Lipschitz form $|\mathrm{bend}(\xi)-\mathrm{bend}(\tau)|\le 2|\xi-\tau|$ (`norm_bendKernel_sub_aligned_le`).
- A conditional bound, in a quadrature model of the PV integral: $\big|\sum_n w_n\,\mathrm{bend}(\hat y_n,\tau,\xi_n)\big| \le \big|\sum_n w_n\cos\theta_n(\hat y_n\cdot\tau)(\hat y_n\times\tau)\big| + 2\sum_n |w_n|\sin\theta_n$ (`norm_bending_sum_le`).

Not formalized: the PV-integral representation itself on $\mathbb{T}^3$ or $\mathbb{R}^3$, and the zero spherical mean of the aligned term $(\hat y\cdot\tau)(\hat y\times\tau)$.

**Effect on the Frohmanian Tether Hypothesis (`PeriodicOrthogonalStrainControl`, part (A)): none.** The sine-depleted remainder is controlled by direction regularity (Hölder $\tau$, which is part-(B)-type input), and that is circular relative to (A). The aligned term is a Calderón–Zygmund-type singular integral of $|\omega|$ with no depletion. Bounding it is as hard as bounding $S$ itself.

What is proved vs. conditional: Proved steps are listed above; the open step `PeriodicBKMIntegrability` (and any other named `Prop` listed above) remains an explicit hypothesis. Every hypothesis is a named `Prop` passed as an explicit argument. Nothing in this repository claims to solve the Clay Millennium problem or global regularity for unmodified 3D Navier–Stokes.

See [`NAMING.md`](NAMING.md) for the canonical names (Frohmanian Tether Hypothesis, symbol 𝔉𝕋) and the old-name glossary.

**Final status:** Statement (B) (`Clay_B_exact ν`) is proven conditionally on `PeriodicBKMIntegrability` (`clay_B_exact_of_integrability`), in the $\mathbb{R}^3$+$\mathbb{Z}^3$-periodicity / unit-cell model above. This is a conditional reduction: it does **not** solve the Clay Millennium problem or prove Navier–Stokes regularity. `PeriodicBKMIntegrability` is open; it is the Clay core and the **only** hypothesis of that headline theorem. Side-route open Props (direction / tether / Riccati / classical citations) are not used by it. The `H³` BKM control and the periodic BKM criterion are proved with no hypothesis Props. Local existence is proved for `ν ≥ 0` by `periodicLocalExistence_of_nonneg`. `PeriodicDirectionCriterion` is now reduced (proved) to `PeriodicDirectionEnstrophyGrowth` + `PeriodicH1BlowupCriterion`, both open here, and further to the weaker `PeriodicDirectionEnstrophyGrowthL1` (`periodicDirectionCriterion_of_growthL1`; CF depletion factor and L¹ Grönwall proved); `PeriodicDirectionRegularity` is open and follows from the open coined `PeriodicBendingRateHiddenProperty` (`periodicDirectionRegularity_of_bending`). `PeriodicH1BlowupCriterion` and `PeriodicDirectionEnstrophyGrowthL1` now reduce (proved, ClassicalSteps.lean, EnergyEquality.lean) to the open classical Props `PeriodicHolderStretchingEstimate`, `PeriodicH2SmoothingRateStd`, `PeriodicH2RootTimeIntegrable` and `PeriodicH3SmoothingRate`; `PeriodicNonlinearEnergyCancellation` and `PeriodicEnstrophyTimeIntegrable` are now proved unconditionally (EnergyCancellation.lean). The older pointwise `PeriodicH2SmoothingRate` is stronger than the standard estimate (discrepancy documented). Kernel audit (`lake env lean AxiomAudit.lean` at `33e0cbf`): **1048** theorems, **285** definitions in `PeriodicNSContinuation`; 0 sorry; axioms only `propext`, `Classical.choice`, `Quot.sound` (see [`AXIOMS.md`](AXIOMS.md)).

## Zenodo archive

- [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23842555.svg)](https://doi.org/10.5281/zenodo.23842555) Classical continuation chain for periodic NS on T³ (main paper) — concept DOI: [10.5281/zenodo.23842555](https://doi.org/10.5281/zenodo.23842555); this version (v12): [10.5281/zenodo.24484161](https://doi.org/10.5281/zenodo.24484161) ([record](https://zenodo.org/records/24484161))
- [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23904622.svg)](https://doi.org/10.5281/zenodo.23904622) Is ‖S‖_{L^∞} ≤ C‖ω‖_{L^∞}? A deep check of PeriodicStrainLinfBound — all versions: [10.5281/zenodo.23904622](https://doi.org/10.5281/zenodo.23904622); latest version: [10.5281/zenodo.23905235](https://doi.org/10.5281/zenodo.23905235)
- [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23906578.svg)](https://doi.org/10.5281/zenodo.23906578) The viscous strain bound: what a ν,t-dependent constant can and cannot give — all versions: [10.5281/zenodo.23906578](https://doi.org/10.5281/zenodo.23906578); latest version: [10.5281/zenodo.23931605](https://doi.org/10.5281/zenodo.23931605)
- [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23930084.svg)](https://doi.org/10.5281/zenodo.23930084) A cubic source for the vorticity maximum, and a recorded gap in the periodic continuation criterion — all versions: [10.5281/zenodo.23930084](https://doi.org/10.5281/zenodo.23930084); latest version: [10.5281/zenodo.23931604](https://doi.org/10.5281/zenodo.23931604)
