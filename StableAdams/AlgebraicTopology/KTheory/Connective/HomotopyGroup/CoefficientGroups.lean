module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.Pi2
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Sphere.CubeQuotient
import StableAdams.AlgebraicTopology.KTheory.Sphere.OddSphere.Vanishing
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coefficient groups of `kuGeom` in positive degrees

* **`redK_csph_odd_eq_zero`**: `K̃(I^{2m+1}/∂) = 0`
  (`StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.reducedKZero_oddSphere_zero`, through the reduced-K identification
  `StableAdams.SphereBottPeriodicity.sphereNative` and the cube/sphere homeomorphism `StableAdams.SphereBottPeriodicity.cubeSphere`);
* **`kuPi_odd_eq_zero`**: `π_{2k+3}(kuGeom) = 0` (`kuRedAddEquiv`);
* **`kuPiEvenInt k : π_{2k+2}(kuGeom) ≃+ ℤ`**: `kuPiTwoInt` followed by the inverses of
  `cubeBottStep` (any orientation; the generator is the one transported, no sign is asserted).
-/

noncomputable section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
open StableAdams.ArithmeticFractureSquare.ClassicalAdams

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-- **`K̃(I^{2m+1}/∂) = 0`.** -/
theorem redK_csph_odd_eq_zero (m : ℕ) (z : redK (CSph (2 * m + 1))) : z = 0 := by
  have hm : 0 < 2 * m + 1 := by omega
  let w := (StableAdams.SphereBottPeriodicity.redHomeomorph (StableAdams.SphereBottPeriodicity.cubeSphere (2 * m + 1) hm)).symm z
  let u := (StableAdams.SphereBottPeriodicity.sphereNative (2 * m + 1) hm).symm w
  have hu : u = 0 := StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.reducedKZero_oddSphere_zero m u
  have hw : w = 0 := by
    have : (StableAdams.SphereBottPeriodicity.sphereNative (2 * m + 1) hm) u = w := AddEquiv.apply_symm_apply _ _
    rw [← this, hu, map_zero]
  have : (StableAdams.SphereBottPeriodicity.redHomeomorph (StableAdams.SphereBottPeriodicity.cubeSphere (2 * m + 1) hm)) w = z := AddEquiv.apply_symm_apply _ _
  rw [← this, hw, map_zero]

/-- **`π_{2k+3}(kuGeom) = 0`.** -/
theorem kuPi_odd_eq_zero (k : ℕ) (x : kuGeom.stableHomotopyGroup (((2 * k + 1 : ℕ) : ℤ) + 2)) : x = 0 := by
  apply (kuRedAddEquiv (2 * k + 1)).injective
  rw [map_zero]
  exact redK_csph_odd_eq_zero (k + 1) _

/-- **`π_{2k+2}(kuGeom) ≃+ ℤ`.** -/
def kuPiEvenInt : ∀ k : ℕ, kuGeom.stableHomotopyGroup (((2 * k : ℕ) : ℤ) + 2) ≃+ ℤ
  | 0 => kuPiTwoInt
  | k + 1 => ((kuRedAddEquiv (2 * (k + 1))).trans ((StableAdams.SphereBottPeriodicity.cubeBottStep (2 * k + 2) (by omega)).symm.trans
      (kuRedAddEquiv (2 * k)).symm)).trans (kuPiEvenInt k)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
