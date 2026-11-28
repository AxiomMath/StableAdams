module

public import StableAdams.AlgebraicTopology.Cohomology.Cup.Basic
public import StableAdams.Topology.Sphere.Defs
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.SphereHomology
import StableAdams.Algebra.Category.ModuleCat.InjectiveOverRat
import TauCeti.AlgebraicTopology.Cohomology.Kronecker

@[expose] public section

set_option autoImplicit false
open CategoryTheory MonoidalCategory
open StableAdams.SphereKTheory.EuclideanUnitSphere
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational.Cohomology

theorem sphere_cohomology_subsingleton (k n : ℕ) (hk : 1 ≤ k)
    (hn : n ≠ 0) (hnk : n ≠ k) : Subsingleton (H (TopCat.of (Sphere k)) n) := by
  obtain ⟨hfin, hrank⟩ := EM.sphere_homology_finite_finrank k hk n
  let := hfin
  have hH : Subsingleton (EM.HQ (Sphere k) n) :=
    Module.finrank_zero_iff.mp (by simpa [hn, hnk] using hrank)
  let : CategoryTheory.Injective (𝟙_ (ModuleCat.{0} ℚ)) := module_injective _
  let e := (TopCat.of (Sphere k)).singularKroneckerEquiv
    (R := 𝟙_ (ModuleCat.{0} ℚ)) (M := 𝟙_ (ModuleCat.{0} ℚ)) ℚ n
  have hs : Subsingleton ((((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} ℚ) n).obj (𝟙_ (ModuleCat.{0} ℚ))).obj
      (TopCat.of (Sphere k))) ⟶ (𝟙_ (ModuleCat.{0} ℚ))) := by
    refine ⟨fun f g => ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : x = 0 := @Subsingleton.elim (EM.HQ (Sphere k) n) hH x 0
    simp [hx]
  exact e.injective.subsingleton

theorem cup_sphere_self {k : ℕ} (hk : 0 < k)
    (a : H (TopCat.of (Sphere k)) k) : cup a a = 0 := by
  let := sphere_cohomology_subsingleton k (k + k) hk (by omega) (by omega)
  exact Subsingleton.elim _ _

end StableAdams.OddSphereHomotopyType.Rational.Cohomology
