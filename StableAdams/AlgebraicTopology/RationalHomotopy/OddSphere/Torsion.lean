module

public import Mathlib.GroupTheory.Torsion
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Defs
public import StableAdams.Topology.Sphere.Defs
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.LoopSpace
import StableAdams.AlgebraicTopology.RationalHomotopy.OddSphere.TorsionOfHomologyIso
import StableAdams.AlgebraicTopology.RationalHomotopy.OddSphere.LoopSpaceCWType
import StableAdams.AlgebraicTopology.RationalHomotopy.OddSphere.LoopSpaceHomologyIso
import StableAdams.AlgebraicTopology.RationalHomotopy.OddSphere.LoopSpaceEilenbergMacLane
import StableAdams.AlgebraicTopology.RationalHomotopy.OddSphere.RationalCoefficients
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false
open CategoryTheory
open scoped Topology.Homotopy
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational

theorem nativeLoop_higher_torsion (n : ℕ) (hEven : Even (n + 2))
    (hBound : EvenEMBound (n + 2)) (x : StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere (n + 3))
    (q : ℕ) (hq : n < q) :
    IsMulTorsion (HomotopyGroup.Pi (q + 2) (Path x x) (Path.refl x)) := by
  let g := loopMap (EM.SpherePostnikovSection.incl (n + 3)) x
  have := sphereLoop_simplyConnected (n + 3) (by omega) x
  have hK := nativeLoop_isKZ (n + 1) (EM.SpherePostnikovSection.incl (n + 3) x)
  have := hK.simplyConnectedSpace (by omega)
  have := hK.subsingleton_pi (q + 2) (by omega) (by omega) (g (Path.refl x))
  apply isMulTorsion_of_homologyIso g (Path.refl x)
    (sphereLoop_hasPointedCWType (n + 3) x)
    (nativeLoop_hasPointedCWType (n + 3) _) _ q
  intro d
  exact isIso_localizedRational_of_rational (TopCat.ofHom g) d
    (nativeLoop_homology_iso n hEven hBound x d)

theorem nativeSphere_higher_torsion (n : ℕ) (hEven : Even (n + 2))
    (hBound : EvenEMBound (n + 2)) (x : StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere (n + 3))
    (j : ℕ) (hj : n + 3 < j + 2) :
    IsMulTorsion (HomotopyGroup.Pi (j + 2) (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere (n + 3)) x) := by
  obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
  have ht := nativeLoop_higher_torsion n hEven hBound x q (by omega)
  intro a
  let e := HomotopyGroup.pathLoopSpaceMulEquiv (X := StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere (n + 3)) (x := x) (q + 1)
  have h := e.toMonoidHom.isOfFinOrder (ht (e.symm a))
  simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using h

theorem oddSphere_torsion_of_evenBound (m : ℕ) (hm : 1 ≤ m)
    (hBound : EvenEMBound (2 * m)) (j : ℕ) (hj : 2 * m + 1 < j + 2)
    (x : StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere (2 * m + 1)) :
    IsMulTorsion (HomotopyGroup.Pi (j + 2) (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere (2 * m + 1)) x) := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * m = n + 2 := ⟨2 * m - 2, by omega⟩
  have he : Even (n + 2) := hn ▸ even_two_mul m
  revert x
  rw [hn] at hBound hj ⊢
  intro x
  exact nativeSphere_higher_torsion n he hBound x j hj

end StableAdams.OddSphereHomotopyType.Rational
