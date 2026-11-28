module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.ArrowCongr
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Identity
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

def NativeMayOperatorComp : Prop :=
  ∀ {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌) (s : (mayOperatorBar X) _⦋q⦌),
    ∃ h, mayOperatorBarGrothArrowAt X (α ≫ θ) s =
      mayOperatorBarGrothArrowAt X θ s ≫
        mayOperatorBarGrothArrowAt X α ((mayOperatorBar X).map θ.op s) ≫ eqToHom h

private theorem comp_cast_normalize {C : Type*} [Category C]
    {a b b' c c' r t : C} (f : a ⟶ b) (g : b ⟶ c) (g' : b' ⟶ c')
    (h₁ : c = r) (h₂ : r = t) (h₃ : b = b') (h₄ : c' = t) (hc : c = c')
    (h : eqToHom h₃ ≫ g' = g ≫ eqToHom hc) :
    (f ≫ g ≫ eqToHom h₁) ≫ eqToHom h₂ =
      (f ≫ eqToHom h₃) ≫ g' ≫ eqToHom h₄ := by
  subst r b' c' t
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  rw [h]

set_option maxHeartbeats 1000000 in
theorem mayOperatorBarGrothArrow_comp_of_operator (H : NativeMayOperatorComp X)
    {s t u : simplexCategoryOf (mayOperatorBar X)} (f : s ⟶ t) (g : t ⟶ u) :
    mayOperatorBarGrothArrow X (f ≫ g) = mayOperatorBarGrothArrow X f ≫ mayOperatorBarGrothArrow X g := by
  let θ := f.down.hom.unop
  let α := g.down.hom.unop
  let x := s.objDown.2
  let y := t.objDown.2
  obtain ⟨h, he⟩ := H θ α x
  change mayOperatorBarGrothArrowAt X (α ≫ θ) x ≫ eqToHom _ =
    (mayOperatorBarGrothArrowAt X θ x ≫ eqToHom
      (congrArg (mayOperatorBarGrothObjAt X) f.down.map_val)) ≫
      mayOperatorBarGrothArrowAt X α y ≫ eqToHom _
  rw [he]
  exact comp_cast_normalize _ _ _ h _ _ _ _ (mayOperatorBarGrothArrowAt_target_cast X α f.down.map_val)

theorem nativeMayGrothLaws_of_operator (H : NativeMayOperatorComp X) :
    MayOperatorBarGrothLaws X :=
  ⟨mayOperatorBarGrothArrow_ident X, mayOperatorBarGrothArrow_comp_of_operator X H⟩

end StableAdams.EvenPicardSpectrum.MayRectification
