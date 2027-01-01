/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import PeriodicNSContinuation.EnergyCancellation
import PeriodicNSContinuation.BKMAssembly
import PeriodicNSContinuation.BKMFinal

/-!
# Unconditional forms of theorems that still take a proved named Prop

`PeriodicNonlinearEnergyCancellation`, `PeriodicDataDivFree` and
`PeriodicLowFreqVorticityBound` are proved in this repository
(`periodicNonlinearEnergyCancellation`, `periodicDataDivFree`,
`periodicLowFreqVorticityBound`). The theorems below cite those proofs and
drop the corresponding hypothesis. The original conditional statements are
unchanged. This does **not** prove `PeriodicBKMIntegrability`, Statement (B),
or the Clay problem.
-/

open Set MeasureTheory FeffermanClayNS NavierStokes3D TorusFourierNS

namespace PeriodicNSContinuation

/-- **Proved, no hypothesis Props.** Energy equality on a solution interval,
obtained from `energy_hasDerivAt` by citing `periodicNonlinearEnergyCancellation`. -/
theorem energy_hasDerivAt_unconditional {ν : ℝ} (hν : 0 < ν)
    {u₀ : VelocityField} {u : TimeDependentVelocity} {p : TimeDependentPressure} {T' : ℝ}
    (hsol : IsPeriodicSmoothSolutionOn ν u₀ (fun _ _ => 0) T' u p) {t : ℝ} (ht : t ∈ Ioo 0 T') :
    HasDerivAt (fun t => hsSq 0 (u t))
      (-(8 * Real.pi ^ 2 * ν) * (h1Sq (u t) - hsSq 0 (u t))) t :=
  energy_hasDerivAt periodicNonlinearEnergyCancellation hν hsol ht

/-- **Proved, no hypothesis Props.** Galerkin solutions from smooth periodic data
stay Hermitian and divergence-free on `[0, T]`, obtained from
`galerkinStructurePreserved_of` by citing `periodicDataDivFree`. -/
theorem galerkinStructurePreserved (ν : ℝ) : GalerkinStructurePreserved ν :=
  galerkinStructurePreserved_of ν periodicDataDivFree

/-- **Proved, no hypothesis Props.** For `s > 5/2`, `PeriodicLogSobolevBKMBound s`,
obtained from `periodicLogSobolevBKMBound_of_lowFreq` by citing
`periodicLowFreqVorticityBound`. -/
theorem periodicLogSobolevBKMBound {s : ℝ} (hs : 5 / 2 < s) : PeriodicLogSobolevBKMBound s :=
  periodicLogSobolevBKMBound_of_lowFreq hs periodicLowFreqVorticityBound

end PeriodicNSContinuation
