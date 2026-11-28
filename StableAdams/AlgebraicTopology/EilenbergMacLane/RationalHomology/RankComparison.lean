module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Primitive
public import StableAdams.Topology.Sphere.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SingularHomology.Smash.FactorComparison
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.PrimitiveRankOne
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational.Cohomology

theorem bijective_of_finrank_one_of_ne_zero {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W] (hV : Module.finrank ℚ V = 1)
    (hW : Module.finrank ℚ W ≤ 1) (φ : V →ₗ[ℚ] W) (hφ : φ ≠ 0) :
    Function.Bijective φ := by
  let : Module.Finite ℚ V := Module.finite_of_finrank_pos (by omega)
  have hr : Module.finrank ℚ (LinearMap.range φ) ≠ 0 := fun h =>
    hφ (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  have hr1 : Module.finrank ℚ (LinearMap.range φ) ≤ Module.finrank ℚ W := Submodule.finrank_le _
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  constructor
  · rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp (by omega)
  · rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (by omega)

theorem isIso_push_of_ranks {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y]
    (g : X ⟶ Y) (d : ℕ) (hd : 0 < d)
    (hX : ∀ q, Module.Finite ℚ (HQ X q) ∧
      Module.finrank ℚ (HQ X q) = if d ∣ q then 1 else 0)
    (hY : ∀ q, Module.Finite ℚ (HQ Y q) ∧
      Module.finrank ℚ (HQ Y q) ≤ if d ∣ q then 1 else 0)
    (hne : ∀ j, 1 ≤ j → push g (d * j) ≠ 0) (q : ℕ) : IsIso (push g q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact StableAdams.ArithmeticFractureSquare.SmashHomologyCompleteComparison.isIso_homologyMap_zero QObj g
  by_cases hdq : d ∣ q
  · obtain ⟨j, hj, rfl⟩ : ∃ j, 1 ≤ j ∧ q = d * j :=
      ⟨q / d, Nat.div_pos (Nat.le_of_dvd hq hdq) hd, (Nat.mul_div_cancel' hdq).symm⟩
    obtain ⟨hfX, hXr⟩ := hX (d * j)
    obtain ⟨hfY, hYr⟩ := hY (d * j)
    letI := hfY
    rw [ConcreteCategory.isIso_iff_bijective]
    exact bijective_of_finrank_one_of_ne_zero
      (by simpa using hXr) (by simpa using hYr) (push g (d * j)).hom
      (fun hz => hne j hj (ModuleCat.hom_ext hz))
  · obtain ⟨hfX, hrX⟩ := hX q
    obtain ⟨hfY, hrY⟩ := hY q
    letI := hfX
    letI := hfY
    have h1 : IsZero (HQ X q) := by
      rw [ModuleCat.isZero_iff_subsingleton]
      exact Module.finrank_zero_iff.mp (by simpa [hdq] using hrX)
    have h2 : IsZero (HQ Y q) := by
      rw [ModuleCat.isZero_iff_subsingleton]
      apply (Module.finrank_zero_iff (R := ℚ)).mp
      simpa [hdq] using hrY
    exact h1.isIso h2 _

theorem isIso_push_of_normalized_generator {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y] [HSpace X]
    (g : C(X,Y)) (k : ℕ) (hk : 0 < k) (hke : Even k)
    (hX : ∀ q, Module.Finite ℚ (HQ (TopCat.of X) q) ∧
      Module.finrank ℚ (HQ (TopCat.of X) q) = if k ∣ q then 1 else 0)
    (hY : ∀ q, Module.Finite ℚ (HQ (TopCat.of Y) q) ∧
      Module.finrank ℚ (HQ (TopCat.of Y) q) ≤ if k ∣ q then 1 else 0)
    (s : C(StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k,X)) (u : H (TopCat.of Y) k)
    (c : HQ (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k)) k)
    (hc : pairing (pullback (TopCat.ofHom (g.comp s)) k u) c = 1)
    (q : ℕ) : IsIso (push (TopCat.ofHom g) q) :=
  isIso_push_of_ranks (TopCat.ofHom g) k hk hX hY
    (fun j hj => homologyMap_ne_zero_of_ranks g k hk hke hX s u c hc j hj) q

end StableAdams.OddSphereHomotopyType.Rational.Cohomology
