module

public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.SegalFunctor
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u v

variable {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {n : ℕ}

def sumSlotObj (j : Fin n) (A : SObj C n) : C :=
  tensorFam A.X (fibL A.π j.succ)

private theorem eq_of_identity_sandwich {D : Type*} [Category D] {P Q : D}
    (k l : P ⟶ Q) (h : 𝟙 P ≫ k ≫ 𝟙 Q = l) : k = l := by
  simpa only [Category.id_comp, Category.comp_id] using h

theorem sumSlot_transport {A B A' B' : SObj C n} (a : A' = A) (b : B = B')
    (f : A ⟶ B) (g : A' ⟶ B')
    (h : ∀ j, eqToHom (congrArg (sumSlotObj j) a) ≫ f j ≫
      eqToHom (congrArg (sumSlotObj j) b) = g j) :
    eqToHom a ≫ f ≫ eqToHom b = g := by
  subst A' B'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply SObj.hom_ext
  intro j
  exact eq_of_identity_sandwich (D := C) (P := sumSlotObj j A) (Q := sumSlotObj j B)
    (f j) (g j) (h j)

theorem singletonSlot_inv_transport {A B : Fin n → C} (e : A = B) (j : Fin n) :
    (sgl A j).inv ≫ eqToHom (congrArg (fun F ↦ tensorFam F (fibL Fin.succ j.succ)) e) =
      eqToHom (congrArg (· j) e) ≫ (sgl B j).inv := by
  subst B
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

theorem sumSlot_heq_of_transport {A B A' B' : SObj C n} (a : A' = A) (b : B = B')
    (f : A ⟶ B) (g : A' ⟶ B')
    (h : eqToHom a ≫ f ≫ eqToHom b = g) : HEq f g := by
  subst A' B'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact heq_of_eq h

end StableAdams.EvenPicardSpectrum.MayRectification
