module

public import StableAdams.AlgebraicTopology.RationalHomotopy.OddSphere.LoopSpaceMap
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.LoopSpace
import Std.Internal.Order.Automation
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false
open TauCeti
open scoped Topology.Homotopy
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational

theorem sphereLoop_pathConnected (n : ℕ) (hn : 2 ≤ n) (x : StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere n) :
    PathConnectedSpace (Path x x) :=
  (pathConnectedSpace_loopSpace_iff_subsingleton_pi1 x).mpr
    (subsingleton_homotopyGroup_sphere_of_lt (n := n) (by simp) (by simpa using (show 1 < n by omega)) x)

theorem sphereLoop_subsingleton (n j : ℕ) (hj : 1 ≤ j) (hjn : j + 1 < n)
    (x : StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere n) (γ : Path x x) :
    Subsingleton (HomotopyGroup.Pi j (Path x x) γ) := by
  have := sphereLoop_pathConnected n (by omega) x
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have : Subsingleton (HomotopyGroup.Pi (i + 2) (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere n) x) :=
    subsingleton_homotopyGroup_sphere_of_lt (n := n)
      (by simp) (by simpa using hjn) x
  exact ((homotopyGroupMulEquivOfPath (N := Fin (i + 1))
    (PathConnectedSpace.somePath γ (Path.refl x))).trans
      (HomotopyGroup.pathLoopSpaceMulEquiv i)).injective.subsingleton

theorem sphereLoop_simplyConnected (n : ℕ) (hn : 3 ≤ n)
    (x : StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere n) : SimplyConnectedSpace (Path x x) := by
  have := sphereLoop_pathConnected n (by omega) x
  exact StableAdams.ArithmeticFractureSquare.SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1
    (fun γ => sphereLoop_subsingleton n 1 le_rfl (by omega) x γ)

theorem sphereLoop_pi_mulEquiv (n : ℕ) (x : StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere (n + 2)) :
    Nonempty (HomotopyGroup.Pi (n + 1) (Path x x) (Path.refl x) ≃* Multiplicative ℤ) := by
  obtain ⟨e⟩ := EM.SpherePostnikovSection.pi_sphere_mulEquiv x
  exact ⟨(HomotopyGroup.pathLoopSpaceMulEquiv n).trans e⟩

theorem nativeLoop_isKZ (n : ℕ) (y : EM.SpherePostnikovSection (n + 2)) :
    EM.IsKZ (n + 1) (Path y y) :=
  (EM.SpherePostnikovSection.isKZ (n + 2)).loopSpace y

theorem nativeLoop_generator_inputs (n : ℕ) (x : StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere (n + 3)) :
    EM.IsKZ (n + 2) (Path (EM.SpherePostnikovSection.incl (n + 3) x)
      (EM.SpherePostnikovSection.incl (n + 3) x)) ∧
    Nonempty (HomotopyGroup.Pi (n + 2) (Path x x) (Path.refl x) ≃* Multiplicative ℤ) ∧
    Function.Bijective (HomotopyGroup.map (N := Fin (n + 2))
      (loopMap (EM.SpherePostnikovSection.incl (n + 3)) x) (loopMap_refl _ _)) := by
  exact ⟨nativeLoop_isKZ (n + 1) _, sphereLoop_pi_mulEquiv (n + 1) x,
    nativeLoop_pi_bijective (n + 3) (n + 1) le_rfl x⟩

end StableAdams.OddSphereHomotopyType.Rational
