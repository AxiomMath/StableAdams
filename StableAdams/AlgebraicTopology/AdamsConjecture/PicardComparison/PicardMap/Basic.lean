module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.Zigzag.Augmentation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.RelativeNerve
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.BaseProjection
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem arrow_eq_to_map {B : Type*} [Category B] {a b a' b' : B}
    {f : a ⟶ b} {g : a' ⟶ b'} (ha : a = a') (hb : b = b')
    (h : Arrow.mk f = Arrow.mk g) :
    f = eqToHom ha ≫ g ≫ eqToHom hb.symm := by
  obtain ⟨_, _, he⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  exact he

def laxConeOfGrothFunctor {D : Type 1} [SmallCategory D] {B : Type 1} [SmallCategory B]
    {F : B ⥤ Cat.{0, 1}} (G : D ⥤ Grothendieck F) : LaxCone ((G ⋙ Grothendieck.forget F) ⋙ F) where
  A a := (G.obj a).fiber
  φ f := (G.map f).fiber
  φ_id a := (Grothendieck.congr (G.map_id a)).trans (by
    rw [Grothendieck.id_fiber, eqToHom_trans]
    rfl)
  φ_comp f g := (Grothendieck.congr (G.map_comp f g)).trans (by
    simp only [Grothendieck.comp_fiber, ← Category.assoc, eqToHom_trans]
    exact Category.assoc _ _ _)

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

structure MayOperatorBarGrothLaws : Prop where
  identity : ∀ s, mayOperatorBarGrothArrow X (𝟙 s) = 𝟙 (mayOperatorBarGrothObj X s)
  composition : ∀ {s t u : simplexCategoryOf (mayOperatorBar X)} (f : s ⟶ t) (g : t ⟶ u),
    mayOperatorBarGrothArrow X (f ≫ g) = mayOperatorBarGrothArrow X f ≫ mayOperatorBarGrothArrow X g

def mayOperatorBarGrothFunctor (h : MayOperatorBarGrothLaws X) :
    simplexCategoryOf (mayOperatorBar X) ⥤ labelledSpectrumTotal where
  obj := mayOperatorBarGrothObj X
  map := mayOperatorBarGrothArrow X
  map_id := h.identity
  map_comp := h.composition

theorem mayOperatorBarGrothFunctor_base (h : MayOperatorBarGrothLaws X) :
    mayOperatorBarGrothFunctor X h ⋙ Grothendieck.forget (pushCat CofSp) = firstTag (mayOperatorBarTag X) := by
  refine CategoryTheory.Functor.ext (mayOperatorBarGrothObj_base X) fun a b f ↦ ?_
  exact arrow_eq_to_map (mayOperatorBarGrothObj_base X a) (mayOperatorBarGrothObj_base X b) (mayOperatorBarGrothArrow_base X f)

def mayOperatorBarLaxCone (h : MayOperatorBarGrothLaws X) :
    LaxCone (firstTag (mayOperatorBarTag X) ⋙ pushCat.{0, 1} CofSp) :=
  mayOperatorBarGrothFunctor_base X h ▸ laxConeOfGrothFunctor (mayOperatorBarGrothFunctor X h)

def mayOperatorBarSpectrumOverBase (p : ℕ) (h : MayOperatorBarGrothLaws X) :
    Over.mk (mayOperatorBarFirstProjection X) ⟶ Over.mk (proj (specY (WJp p))) :=
  Over.homMk (spectrumOverTagOfLax (firstTag (mayOperatorBarTag X)) p (mayOperatorBarLaxCone X h))
    (spectrumOverTagOfLax_over (firstTag (mayOperatorBarTag X)) p (mayOperatorBarLaxCone X h))

end StableAdams.EvenPicardSpectrum.MayRectification
