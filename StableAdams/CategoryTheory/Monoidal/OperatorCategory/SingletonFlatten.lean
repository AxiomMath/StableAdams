module

public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.SegalFunctor
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u v

variable {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C] {ι : Type} (X : ι → C)

private theorem flat_sgl_list (l : List ι) : l.flatMap (fun j ↦ [j]) = l := by
  induction l with
  | nil => rfl
  | cons j l ih => exact congrArg (j :: ·) ih

private theorem singleton_unitor_cancel {C : Type*} [Category C] [MonoidalCategory C] (A B : C) :
    (A ◁ (λ_ B).inv ≫ (α_ A (𝟙_ C) B).inv) ≫ (ρ_ A).hom ▷ B = 𝟙 _ := by
  monoidal

private theorem singleton_flat_step {C : Type*} [Category C] [MonoidalCategory C]
    {A U V W : C} (f : U ⟶ V) (g : V ⟶ W) (h : U = W) (he : f ≫ g = eqToHom h) :
    ((A ◁ (λ_ U).inv ≫ (α_ A (𝟙_ C) U).inv) ≫ (A ⊗ 𝟙_ C) ◁ f) ≫
        ((ρ_ A).hom ⊗ₘ g) = eqToHom (congrArg (A ⊗ ·) h) := by
  rw [Category.assoc, whiskerLeft_comp_tensorHom, he]
  rw [MonoidalCategory.tensorHom_def, ← Category.assoc, singleton_unitor_cancel,
    Category.id_comp, whiskerLeft_eqToHom]

theorem flatIso_singleton_cancel (l : List ι) :
    (flatIso X (fun j ↦ [j]) l).hom ≫ mapFam (fun j ↦ (ρ_ (X j)).hom) l =
      eqToHom (congrArg (tensorFam X) (flat_sgl_list l)) := by
  induction l with
  | nil => exact Category.id_comp (𝟙 (𝟙_ C))
  | cons j l ih =>
    exact singleton_flat_step (A := X j) (flatIso X (fun j ↦ [j]) l).hom
      (mapFam (fun j ↦ (ρ_ (X j)).hom) l) (congrArg (tensorFam X) (flat_sgl_list l)) ih

variable {n : ℕ} (A : Fin n → C)

private theorem flatIso_cancel_of_singleton (B : Fin n → List (Fin n))
    (h : B = fun j ↦ [j]) (l : List (Fin n)) :
    (flatIso A B l).hom ≫ mapFam
        (fun j ↦ eqToHom (congrArg (tensorFam A) (congrFun h j)) ≫ (ρ_ (A j)).hom) l =
      eqToHom (congrArg (tensorFam A)
        ((congrArg (List.flatMap · l) h).trans (flat_sgl_list l))) := by
  subst B
  simpa only [congrFun, eqToHom_refl, Category.id_comp] using flatIso_singleton_cancel A l

theorem flatIso_receiver_singleton_cancel (l : List (Fin n)) :
    (flatIso A (fun j ↦ fibL Fin.succ j.succ) l).hom ≫ mapFam (fun j ↦ (sgl A j).hom) l =
      eqToHom (congrArg (tensorFam A)
        ((congrArg (List.flatMap · l) (funext (fun j ↦ fib_succ j))).trans (flat_sgl_list l))) := by
  let B := fun j : Fin n ↦ fibL Fin.succ j.succ
  let h : B = fun j ↦ [j] := funext fun j ↦ fib_succ j
  exact flatIso_cancel_of_singleton A B h l

end StableAdams.EvenPicardSpectrum.MayRectification
