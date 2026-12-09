module

public import StableAdams.AlgebraicTopology.Completion.Rational.Basic
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.Completion.UniverseLift.ModPCompletion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Finsupp
open StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Totalization
open StableAdams.ArithmeticFractureSquare.BKRational

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

section Coefficients

variable {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)

private def coeffs {X : Type u} (a : X →₀ R) : X →₀ S :=
  a.mapRange e e.map_zero

private theorem coeffs_add {X : Type u} (a b : X →₀ R) :
    coeffs e (a + b) = coeffs e a + coeffs e b := by
  ext x
  exact e.map_add (a x) (b x)

private theorem aug_coeffs {X : Type u} (a : X →₀ R) :
    aug S (coeffs e a) = e (aug R a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [coeffs, aug]
  | add a b ha hb => rw [coeffs_add, aug_add, aug_add, ha, hb, map_add]
  | single x r => simp [coeffs, aug_single]

private def coeffAffine {X : Type u} (a : A R X) : A S X :=
  ⟨coeffs e a.1, by rw [aug_coeffs, a.2, map_one]⟩

private theorem coeffAffine_bijective (X : Type u) : Function.Bijective (coeffAffine e (X := X)) := by
  let rev := coeffAffine e.symm (X := X)
  have h₁ : Function.LeftInverse rev (coeffAffine e (X := X)) := fun a => by
    apply Subtype.ext
    ext x
    exact e.symm_apply_apply (a.1 x)
  have h₂ : Function.RightInverse rev (coeffAffine e (X := X)) := fun a => by
    apply Subtype.ext
    ext x
    exact e.apply_symm_apply (a.1 x)
  exact ⟨h₁.injective, h₂.surjective⟩

private theorem coeffs_flat {X : Type u} (a : A R X →₀ R) :
    coeffs e (flat a) = flat (mapDomain (coeffAffine e (X := X)) (coeffs e a)) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [coeffs, flat]
  | add a b ha hb =>
    rw [flat_add, coeffs_add, coeffs_add, mapDomain_add, flat_add, ha, hb]
  | single a r =>
    rw [flat_single, show coeffs e (single a r) = single a (e r) from mapRange_single,
      mapDomain_single, flat_single]
    ext x
    exact e.map_mul r (a.1 x)

private def monadCoefficients :
    MonadCompare (𝟭 (Type u)) (Affine.monad R) (Affine.monad S) where
  lam X := TypeCat.ofHom (coeffAffine e (X := X))
  nat φ := by
    ext a
    exact Subtype.ext (mapDomain_mapRange φ a.1 e e.map_zero e.map_add).symm
  eta X := by
    ext x
    apply Subtype.ext
    change coeffs e (single x 1) = single x 1
    simp [coeffs]
  mu X := by
    ext a
    exact Subtype.ext (coeffs_flat e a.1)

private def simplicialCoefficients :
    MonadCompare (𝟭 SSet.{u}) (simplicialMonad R) (simplicialMonad S) :=
  MonadCompare.postcomp (monadCoefficients e)

private theorem isIso_simplicialCoefficients (X : SSet.{u}) :
    IsIso ((simplicialCoefficients e).lam X) := by
  haveI : ∀ K, IsIso (((simplicialCoefficients e).lam X).app K) :=
    fun K => (isIso_iff_bijective _).2 (coeffAffine_bijective e (X.obj K))
  exact NatIso.isIso_of_isIso_app _

private abbrev resolutionCoefficients (X : SSet.{u}) :
    resolution (simplicialMonad R) X ⟶ resolution (simplicialMonad S) X :=
  (simplicialCoefficients e).resCompare X

private theorem resolutionCoefficients_coaug (X : SSet.{u}) (n : SimplexCategory) :
    coaug (simplicialMonad R) X n ≫ (resolutionCoefficients e X).app n =
      coaug (simplicialMonad S) X n :=
  (simplicialCoefficients e).coaug_compare X n

private theorem resolutionCoefficients_natural {X Y : SSet.{u}} (f : X ⟶ Y) :
    resolutionMap (simplicialMonad R) f ≫ resolutionCoefficients e Y =
      resolutionCoefficients e X ≫ resolutionMap (simplicialMonad S) f :=
  (simplicialCoefficients e).resCompare_natural X f

end Coefficients

section UniverseComparison

private abbrev U := SSet.uliftFunctor.{1, 0}

private def flattenCoefficients (R : Type) [CommRing R] :
    ULift.{1} (ULift.{0} R) ≃+* ULift.{1} R where
  toFun x := ⟨x.down.down⟩
  invFun x := ⟨⟨x.down⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable (R : Type) [CommRing R]

private abbrev lowMonad := simplicialMonad (ULift.{0} R)
private abbrev highMonad := simplicialMonad (ULift.{1} R)

private def liftResolution (K : SSet.{0}) :
    resolution (lowMonad R) K ⋙ U ⟶ resolution (highMonad R) (U.obj K) :=
  resUlift.{1} (R := ULift.{0} R) K ≫ resolutionCoefficients (flattenCoefficients R) (U.obj K)

private theorem liftResolution_natural {X Y : SSet.{0}} (f : X ⟶ Y) :
    Functor.whiskerRight (resolutionMap (lowMonad R) f) U ≫ liftResolution R Y =
      liftResolution R X ≫ resolutionMap (highMonad R) (U.map f) := by
  unfold liftResolution
  rw [← Category.assoc, resUlift_natural, Category.assoc, resolutionCoefficients_natural,
    ← Category.assoc]

private theorem liftResolution_coaug (K : SSet.{0}) (n : SimplexCategory) :
    U.map (coaug (lowMonad R) K n) ≫ (liftResolution R K).app n =
      coaug (highMonad R) (U.obj K) n := by
  unfold liftResolution
  rw [NatTrans.comp_app, ← Category.assoc, coaug_resUlift, resolutionCoefficients_coaug]

private def liftCompletion (K : SSet.{0}) :
    U.obj (Tot.obj (resolution (lowMonad R) K)) ⟶
      Tot.obj (resolution (highMonad R) (U.obj K)) :=
  totU (resolution (lowMonad R) K) ≫ Tot.map (liftResolution R K)

private theorem liftCompletion_isIso (K : SSet.{0}) : IsIso (liftCompletion R K) := by
  haveI := isIso_totU.{1, 0} (resolution (lowMonad R) K)
  haveI := isIso_resUlift.{1} (R := ULift.{0} R) K
  haveI : IsIso (resolutionCoefficients (flattenCoefficients R) (U.obj K)) :=
    (simplicialCoefficients (flattenCoefficients R)).isIso_resCompare (U.obj K)
      (isIso_simplicialCoefficients _)
  haveI : IsIso (liftResolution R K) := by
    unfold liftResolution
    infer_instance
  unfold liftCompletion
  infer_instance

private theorem liftCompletion_natural {X Y : SSet.{0}} (f : X ⟶ Y) :
    U.map (Tot.map (resolutionMap (lowMonad R) f)) ≫ liftCompletion R Y =
      liftCompletion R X ≫ Tot.map (resolutionMap (highMonad R) (U.map f)) := by
  unfold liftCompletion
  rw [← Category.assoc, totU_natural, Category.assoc, Category.assoc,
    ← Tot.map_comp, ← Tot.map_comp, liftResolution_natural]

private theorem liftCompletion_unit (K : SSet.{0}) :
    U.map (totLift (augmentedResolution (lowMonad R) K).hom) ≫ liftCompletion R K =
      totLift (augmentedResolution (highMonad R) (U.obj K)).hom := by
  unfold liftCompletion
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Tot.map (liftResolution R K))
      (totLift_totU.{1, 0} (augmentedResolution (lowMonad R) K).hom)).trans ?_)
  exact (totLift_comp _ _).trans (congrArg totLift
    (NatTrans.ext (funext fun n => liftResolution_coaug R K n)))

private def liftCompletionNatIso :
    (resolutionFunctor (lowMonad R) ⋙ Tot) ⋙ U ≅
      U ⋙ (resolutionFunctor (highMonad R) ⋙ Tot) := by
  let α : (resolutionFunctor (lowMonad R) ⋙ Tot) ⋙ U ⟶
      U ⋙ (resolutionFunctor (highMonad R) ⋙ Tot) :=
    { app := liftCompletion R
      naturality := fun _ _ f => liftCompletion_natural R f }
  haveI : ∀ K, IsIso (α.app K) := liftCompletion_isIso R
  haveI : IsIso α := NatIso.isIso_of_isIso_app α
  exact asIso α

def modPCompletionULiftIso (p : ℕ) [Fact p.Prime] :
    completionFunctor.{0} p ⋙ U ≅ U ⋙ completionFunctor.{1} p :=
  liftCompletionNatIso (ZMod p)

theorem modPCompletionULiftIso_unit (p : ℕ) [Fact p.Prime] (K : SSet.{0}) :
    U.map (completionUnit.{0} p K) ≫ (modPCompletionULiftIso p).hom.app K =
      completionUnit.{1} p (U.obj K) :=
  liftCompletion_unit (ZMod p) K

def ratCompletionULiftIso :
    ratCompletionFunctor.{0} ⋙ U ≅ U ⋙ ratCompletionFunctor.{1} :=
  liftCompletionNatIso ℚ

theorem ratCompletionULiftIso_unit (K : SSet.{0}) :
    U.map (ratCompletionUnit.{0} K) ≫ ratCompletionULiftIso.hom.app K =
      ratCompletionUnit.{1} (U.obj K) :=
  liftCompletion_unit ℚ K

theorem literalArithmeticLift_right (p : ℕ) [Fact p.Prime] (K : SSet.{0}) :
    U.map (ratCompletionFunctor.{0}.map (completionUnit.{0} p K)) ≫
      ratCompletionULiftIso.hom.app (completion.{0} p K) ≫
      ratCompletionFunctor.{1}.map ((modPCompletionULiftIso p).hom.app K) =
    ratCompletionULiftIso.hom.app K ≫
      ratCompletionFunctor.{1}.map (completionUnit.{1} p (U.obj K)) := by
  have h : U.map (ratCompletionFunctor.{0}.map (completionUnit.{0} p K)) ≫
      ratCompletionULiftIso.hom.app (completion.{0} p K) =
    ratCompletionULiftIso.hom.app K ≫
      ratCompletionFunctor.{1}.map (U.map (completionUnit.{0} p K)) :=
    ratCompletionULiftIso.hom.naturality (completionUnit.{0} p K)
  rw [← Category.assoc, h, Category.assoc, ← ratCompletionFunctor.{1}.map_comp,
    modPCompletionULiftIso_unit]

theorem literalArithmeticLift_left (p : ℕ) [Fact p.Prime] (K : SSet.{0}) :
    U.map (ratCompletionUnit.{0} (completion.{0} p K)) ≫
      ratCompletionULiftIso.hom.app (completion.{0} p K) ≫
      ratCompletionFunctor.{1}.map ((modPCompletionULiftIso p).hom.app K) =
    (modPCompletionULiftIso p).hom.app K ≫
      ratCompletionUnit.{1} (completion.{1} p (U.obj K)) := by
  rw [← Category.assoc, ratCompletionULiftIso_unit]
  exact (ratCompletionUnit_naturality ((modPCompletionULiftIso p).hom.app K)).symm

end UniverseComparison

end StableAdams.ArithmeticFractureSquare.ModP.Et
