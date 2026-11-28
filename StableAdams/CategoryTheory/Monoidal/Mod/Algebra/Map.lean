module

public import StableAdams.CategoryTheory.Monoidal.Mod.Algebra.Monoid

@[expose] public section

open CategoryTheory MonoidalCategory Limits MonObj BraidedCategory

universe v u
noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum.AlgebraUnder

open StableAdams.SectionedFibrationClassification.SymSp.ModLim StableAdams.SectionedFibrationClassification.SymSp.RelSmash

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {R A B : C} [MonObj R] [IsCommMonObj R] [MonObj A] [IsCommMonObj A]
  [MonObj B] [IsCommMonObj B]
  {f : R ⟶ A} [IsMonHom f] {f' : R ⟶ B} [IsMonHom f']
  (g : A ⟶ B) [IsMonHom g] (h : f ≫ g = f')

def map : carrier f ⟶ carrier f' :=
  homMk R g (by
    change (f ▷ A ≫ μ) ≫ g = R ◁ g ≫ f' ▷ B ≫ μ
    rw [Category.assoc, IsMonHom.mul_hom, tensorHom_def', Category.assoc,
      ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, h])

theorem map_hom : (map g h).hom = g := rfl

instance mapIsMonHom : IsMonHom (map g h) where
  one_hom := by
    apply Mod.hom_ext
    exact h
  mul_hom := by
    refine Mod.hom_ext _ _ (relπ_hom_ext R ?_)
    change relπ R (carrier f) (carrier f) ≫ (multiplication f).hom ≫ (map g h).hom =
      relπ R (carrier f) (carrier f) ≫ ((map g h) ⊗ₘ (map g h)).hom ≫
        (multiplication f').hom
    rw [quotient_multiplication_assoc, relπ_tensorHom_assoc, quotient_multiplication]
    change μ ≫ g = (g ⊗ₘ g) ≫ μ
    exact IsMonHom.mul_hom g

end StableAdams.EilenbergMacLaneRingSpectrum.AlgebraUnder
