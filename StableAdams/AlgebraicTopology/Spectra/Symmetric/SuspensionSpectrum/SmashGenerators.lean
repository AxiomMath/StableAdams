module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Adjunction
import Mathlib.Tactic.Lemma
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Levels

@[expose] public section

/-!
# Generators of `F₀A ∧_𝕊 F₀B` and the comparison `μ⁻¹` in every degree (support)
-/

open CategoryTheory MonoidalCategory Limits BraidedCategory

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim
open scoped DayFunctor

local notation "𝕊" => SymmetricSequence.sphere

/-- The free module action on the unit inclusion is the identity. -/
lemma gU_sm_free (Y : SymmetricSequence.{0}) :
    𝕊 ◁ gU Y ≫ (α_ 𝕊 𝕊 Y).inv ≫ (MonObj.mul : 𝕊 ⊗ 𝕊 ⟶ 𝕊) ▷ Y = 𝟙 _ := by
  rw [gU_def]
  calc _ = ((ρ_ 𝕊).inv ≫ 𝕊 ◁ (MonObj.one : 𝟙_ _ ⟶ 𝕊) ≫ (MonObj.mul : 𝕊 ⊗ 𝕊 ⟶ 𝕊)) ▷ Y := by
        monoidal
    _ = 𝟙 _ := by rw [MonObj.mul_one]; simp

/-- The Day unit with its codomain written as a level of the Day product. -/
noncomputable def ηd (X Y : SymmetricSequence.{0}) (x y : FiniteBijection) :
    X.functor.obj x ⊗ Y.functor.obj y ⟶ (X ⊗ Y).functor.obj (x ⊗ y) :=
  (DayFunctor.η X Y).app (x, y)

lemma ηd_eq (X Y : SymmetricSequence.{0}) (x y : FiniteBijection) :
    ηd X Y x y = (DayFunctor.η X Y).app (x, y) := rfl

@[reassoc]
lemma ηd_whiskerLeft (F : SymmetricSequence.{0}) {G G' : SymmetricSequence.{0}} (g : G ⟶ G')
    (x y : FiniteBijection) :
    ηd F G x y ≫ (F ◁ g).natTrans.app (x ⊗ y) = F.functor.obj x ◁ g.natTrans.app y ≫ ηd F G' x y :=
  DayFunctor.η_app_comp_whiskerLeft_natTrans_app F g x y

@[reassoc]
lemma ηd_assoc_inv (F G H : SymmetricSequence.{0}) (x y z : FiniteBijection) :
    F.functor.obj x ◁ ηd G H y z ≫ ηd F (G ⊗ H) x (y ⊗ z) ≫ (α_ F G H).inv.natTrans.app (x ⊗ (y ⊗ z)) =
      (α_ _ _ _).inv ≫ ηd F G x y ▷ H.functor.obj z ≫ ηd (F ⊗ G) H (x ⊗ y) z ≫
        ((F ⊗ G) ⊗ H).functor.map (α_ x y z).hom :=
  η_assoc_inv F G H x y z

end StableAdams.SectionedFibrationClassification.SymSp
