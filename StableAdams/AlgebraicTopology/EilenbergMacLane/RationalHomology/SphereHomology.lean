module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Defs
public import StableAdams.Topology.Sphere.Defs
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import TauCeti.Geometry.Sphere.Circle
public import Mathlib.Algebra.Category.ModuleCat.Colimits
import TauCeti.AlgebraicTopology.Singular.Sphere

@[expose] public section

set_option autoImplicit false
open CategoryTheory AlgebraicTopology TauCeti StableAdams.SphereKTheory.EuclideanUnitSphere
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational.EM

def sphereHomologyIso (n q : ℕ) :
    HQ (Sphere n) q ≅ ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.sphere.{0} n) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).mapIso
    (TopCat.isoOfHomeo Homeomorph.ulift.symm)

theorem sphere_homology_finite_finrank (n : ℕ) (hn : 1 ≤ n) (q : ℕ) :
    Module.Finite ℚ (HQ (Sphere n) q) ∧
      Module.finrank ℚ (HQ (Sphere n) q) = if q = 0 ∨ q = n then 1 else 0 := by
  let e := (sphereHomologyIso n q).toLinearEquiv
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, ModuleCat.finrank_singularHomology_sphere]
  by_cases hq : q = 0
  · subst q
    simp
    omega
  · by_cases hqn : q = n <;> simp [hq, hqn] <;> omega

def circleHomologyIso (q : ℕ) : HQ (Sphere 1) q ≅ HQ Circle q :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).mapIso
    (TopCat.isoOfHomeo TauCeti.EuclideanSpace.sphereHomeomorphCircle)

theorem circle_homology_finite_finrank (q : ℕ) :
    Module.Finite ℚ (HQ Circle q) ∧
      Module.finrank ℚ (HQ Circle q) = if q = 0 ∨ q = 1 then 1 else 0 := by
  let e := (circleHomologyIso q).toLinearEquiv
  obtain ⟨hfin, hrank⟩ := sphere_homology_finite_finrank 1 le_rfl q
  exact ⟨Module.Finite.equiv e, by rw [← e.finrank_eq, hrank]⟩

end StableAdams.OddSphereHomotopyType.Rational.EM
