module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.GeneratorRelativeCW
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.IsoTransfer
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits
open StableAdams.ArithmeticFractureSquare.StrictLocalization

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

universe u

private theorem reflect_scalar_along_iso {C : Type*} [Category C] [Preadditive C]
    {A B : C} (e : A ≅ B) (f : A ⟶ A) (g : B ⟶ B)
    (h : f ≫ e.hom = e.hom ≫ g) (s : ℤ) (hg : g = s • 𝟙 B) :
    f = s • 𝟙 A := by
  apply (cancel_mono e.hom).1
  rw [h, hg, Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.id_comp, Category.comp_id]

theorem homology_scalar_of_ulift_space {C : Type*} [Category C] [Preadditive C]
    [HasCoproducts.{0} C] [HasCoproducts.{u} C] [CategoryWithHomology C]
    (M : C) {X : TopCat.{0}} (f : X ⟶ X) (i : ℕ) (s : ℤ)
    (h : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (uliftC.{u} f.hom))) M i =
      s • 𝟙 _) :
    SSet.homologyMap (TopCat.toSSet.map f) M i = s • 𝟙 _ := by
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) i
  let e := H.mapIso (ulChainIso.{u} M X)
  let f₀ := SSet.homologyMap (TopCat.toSSet.map f) M i
  let f₁ := SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (uliftC.{u} f.hom))) M i
  have hcomm : f₁ ≫ e.hom = e.hom ≫ f₀ := by
    have h₀ := congrArg H.map (ulChainIso_naturality.{u} M f)
    simp only [Functor.map_comp] at h₀
    exact h₀
  have ha : e.hom ≫ f₀ ≫ e.inv = f₁ :=
    (Category.assoc _ _ _).symm.trans (e.comp_inv_eq.2 hcomm.symm)
  exact reflect_scalar_along_iso e.symm f₀ f₁ ((e.inv_comp_eq.2 ha.symm).symm) s h

set_option backward.isDefEq.respectTransparency false in
theorem homology_scalar_of_coeff_functor
    {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    [HasCoproducts.{0} C] [HasCoproducts.{0} D] [CategoryWithHomology C] [CategoryWithHomology D]
    (F : C ⥤ D) [F.Additive] [F.Faithful]
    [∀ T : Type, PreservesColimitsOfShape (Discrete T) F] [F.PreservesHomology]
    {M : C} {N : D} (e : F.obj M ≅ N) {X : SSet.{0}} (f : X ⟶ X) (i : ℕ) (s : ℤ)
    (h : SSet.homologyMap f N i = s • 𝟙 _) :
    SSet.homologyMap f M i = s • 𝟙 _ := by
  let α := SSet.chainComplexFunctorObjCompMapIso F M
  let β := (SSet.chainComplexFunctor D).mapIso e
  let H := HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) i
  let g := (F.mapHomologicalComplex _).map (SSet.chainComplexMap f M)
  let d := α.app X ≪≫ β.app X
  have hs : g ≫ d.hom = d.hom ≫ SSet.chainComplexMap f N := by
    have hα : g ≫ α.hom.app X = α.hom.app X ≫ SSet.chainComplexMap f (F.obj M) :=
      α.hom.naturality f
    have hβ : SSet.chainComplexMap f (F.obj M) ≫ β.hom.app X =
      β.hom.app X ≫ SSet.chainComplexMap f N := β.hom.naturality f
    simp only [d, Iso.trans_hom, Iso.app_hom]
    rw [← Category.assoc, hα, Category.assoc, hβ, Category.assoc]
  have hh := congrArg H.map hs
  simp only [Functor.map_comp] at hh
  have hg : H.map g = s • 𝟙 _ := reflect_scalar_along_iso (H.mapIso d) _ _ hh s h
  let K := X.chainComplex M
  let c := (K.sc i).mapHomologyIso F
  have hnat : H.map g ≫ c.hom = c.hom ≫ F.map (SSet.homologyMap f M i) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) i).map
        (SSet.chainComplexMap f M)) F
  apply F.map_injective
  rw [F.map_zsmul, F.map_id]
  apply (cancel_epi c.hom).1
  refine hnat.symm.trans ((congrArg (· ≫ c.hom) hg).trans ?_)
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp]
  exact congrArg (s • ·) (Category.comp_id c.hom).symm

theorem homology_scalar_of_ulift {R : Type} [CommRing R] {X : TopCat.{0}}
    (f : X ⟶ X) (i : ℕ) (s : ℤ)
    (h : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (uliftC.{u} f.hom)))
      (ModuleCat.of (ULift.{u} R) (ULift.{u} R)) i = s • 𝟙 _) :
    SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of R R) i = s • 𝟙 _ :=
  homology_scalar_of_coeff_functor (coeffFunctor.{u} R) (coeffFunctorIso.{u} R)
    (TopCat.toSSet.map f) i s (homology_scalar_of_ulift_space _ f i s h)

end StableAdams.PLocalStableAdamsConjecture
