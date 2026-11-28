module

public import StableAdams.AlgebraicTopology.Hurewicz.Cubical.Isomorphism
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral Hurewicz comparison in the universe of the space

The universe-polymorphic Hurewicz equivalence transports an actual
homology isomorphism to a homotopy bijection when all lower groups vanish.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare.AbelianPresentation
open TauCeti
open scoped Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- A homology isomorphism gives a homotopy bijection in the first nonzero degree. -/
theorem bijective_homotopyMap_of_hurewiczU (k : ℕ)
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (g : C(A, B)) {a : A} {b : B} (hg : g a = b)
    (hA : ∀ j < k + 2, Subsingleton (HomotopyGroup (Fin j) A a))
    (hB : ∀ j < k + 2, Subsingleton (HomotopyGroup (Fin j) B b))
    (hH : IsIso (HomologicalComplex.homologyMap
      ((singularChains KZ.{u}).map (TopCat.ofHom g)) (k + 2))) :
    Function.Bijective (HomotopyGroup.map (N := Fin (k + 2)) g hg) := by
  let eA := hurewiczU hA
  let eB := hurewiczU hB
  have hb := (ConcreteCategory.isIso_iff_bijective _).1 hH
  have hfac : HomotopyGroup.map (N := Fin (k + 2)) g hg =
      fun α => Additive.toMul (eB.symm (HomologicalComplex.homologyMap
        ((singularChains KZ.{u}).map (TopCat.ofHom g)) (k + 2)
          (eA (Additive.ofMul α)))) := by
    funext α
    have hn := hurewiczHomU_naturality (n := k + 1) g hg (Additive.ofMul α)
    change _ = Additive.toMul (eB.symm _)
    rw [show HomologicalComplex.homologyMap
        ((singularChains KZ.{u}).map (TopCat.ofHom g)) (k + 2)
          (eA (Additive.ofMul α)) = eB (Additive.ofMul (HomotopyGroup.map g hg α)) from hn,
      AddEquiv.symm_apply_apply]
    rfl
  rw [hfac]
  exact Additive.toMul.bijective.comp
    (eB.symm.bijective.comp (hb.comp (eA.bijective.comp Additive.ofMul.bijective)))

/-- Vanishing integral homology kills the first possible nonzero homotopy group. -/
theorem subsingleton_homotopy_of_hurewiczU (k : ℕ)
    {A : Type u} [TopologicalSpace A] {a : A}
    (hA : ∀ j < k + 2, Subsingleton (HomotopyGroup (Fin j) A a))
    (hH : Subsingleton
      (((singularChains KZ.{u}).obj (TopCat.of A)).homology (k + 2))) :
    Subsingleton (HomotopyGroup (Fin (k + 2)) A a) := by
  let _ := hH
  have : Subsingleton (Additive (HomotopyGroup (Fin (k + 2)) A a)) :=
    (hurewiczU hA).injective.subsingleton
  exact Additive.ofMul.injective.subsingleton

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
