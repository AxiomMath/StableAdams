module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.CoCartesianFibration
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem arrow_mk_transport_id {C : Type*} [Category C] (F : C ⥤ C)
    (hF : F = 𝟭 C) {S A B : C} (f : A ⟶ B) (h : S = F.obj A) :
    Arrow.mk (eqToHom h ≫ F.map f) = Arrow.mk f := by
  cases hF
  subst S
  simp

theorem laxSimp_mk₁_top_arrow {B : Type 1} [SmallCategory B]
    {F : B ⥤ Cat.{0, 1}} (L : LaxCone F) {x y : B} (f : x ⟶ y) :
    Arrow.mk (topv (laxSimp L (ComposableArrows.mk₁ f))).hom =
      Arrow.mk (L.φ f) := by
  let c := ComposableArrows.mk₁ f
  have ht : topv (laxSimp L c) = pushTop L c :=
    eq_of_heq ((topv_eq_ev _).trans (heq_of_eq (LVFam.ev_toSimp _ _)))
  rw [ht]
  let g := toTop c (Fin.last 1)
  have hg : g = 𝟙 y := c.map_id (Fin.last 1)
  have hF : Fm F g = 𝟭 (F.obj y).α := (congrArg (Fm F) hg).trans (Fm_id F y)
  change Arrow.mk (eqToHom _ ≫ (Fm F g).map (L.φ c.hom)) = Arrow.mk (L.φ f)
  refine (arrow_mk_transport_id (Fm F g) hF _ _).trans ?_
  rfl

theorem transportedGrothCone_arrow {D B : Type 1} [SmallCategory D] [SmallCategory B]
    {F : B ⥤ Cat.{0, 1}} (G : D ⥤ Grothendieck F) (T : D ⥤ B)
    (h : G ⋙ Grothendieck.forget F = T) {s t : D} (f : s ⟶ t) :
    HEq (Arrow.mk (((h ▸ laxConeOfGrothFunctor G : LaxCone (T ⋙ F))).φ f))
      (Arrow.mk (G.map f).fiber) := by
  cases h
  rfl

end StableAdams.EvenPicardSpectrum.MayRectification
