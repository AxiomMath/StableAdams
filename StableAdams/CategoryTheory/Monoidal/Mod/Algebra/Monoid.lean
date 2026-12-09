module

public import StableAdams.CategoryTheory.Monoidal.Mod.Algebra.Multiplication

@[expose] public section

open CategoryTheory MonoidalCategory Limits MonObj BraidedCategory

universe v u
noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum.AlgebraUnder

open StableAdams.SectionedFibrationClassification.SymSp.ModLim StableAdams.SectionedFibrationClassification.SymSp.RelSmash

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {R A : C} [MonObj R] [IsCommMonObj R] [MonObj A] [IsCommMonObj A]
  (f : R ⟶ A) [IsMonHom f]

theorem unit_multiplication :
    unit f ▷ carrier f ≫ multiplication f = (λ_ (carrier f)).hom := by
  refine Mod.hom_ext _ _ (relπ_hom_ext R ?_)
  change relπ R (𝟙_ (Mod C R)) (carrier f) ≫ (unit f ▷ carrier f).hom ≫
      (multiplication f).hom =
    relπ R (𝟙_ (Mod C R)) (carrier f) ≫ (λ_ (carrier f)).hom.hom
  rw [relπ_whiskerRight_assoc, quotient_multiplication, unit_hom,
    relπ_leftUnitor, carrier_action]
  rfl

theorem multiplication_unit :
    carrier f ◁ unit f ≫ multiplication f = (ρ_ (carrier f)).hom := by
  refine Mod.hom_ext _ _ (relπ_hom_ext R ?_)
  change relπ R (carrier f) (𝟙_ (Mod C R)) ≫ (carrier f ◁ unit f).hom ≫
      (multiplication f).hom =
    relπ R (carrier f) (𝟙_ (Mod C R)) ≫ (ρ_ (carrier f)).hom.hom
  rw [relπ_whiskerLeft_assoc, quotient_multiplication, unit_hom,
    relπ_rightUnitor]
  exact (carrier_right_action f).symm

theorem multiplication_assoc :
    multiplication f ▷ carrier f ≫ multiplication f =
      (α_ (carrier f) (carrier f) (carrier f)).hom ≫
        carrier f ◁ multiplication f ≫ multiplication f := by
  refine Mod.hom_ext _ _ (relπ_hom_ext₃ R ?_)
  change relπ R (carrier f) (carrier f) ▷ (carrier f).X ≫
      relπ R (carrier f ⊗ carrier f) (carrier f) ≫
      (multiplication f ▷ carrier f).hom ≫ (multiplication f).hom =
    relπ R (carrier f) (carrier f) ▷ (carrier f).X ≫
      relπ R (carrier f ⊗ carrier f) (carrier f) ≫
      (α_ (carrier f) (carrier f) (carrier f)).hom.hom ≫
      (carrier f ◁ multiplication f).hom ≫ (multiplication f).hom
  rw [relπ_whiskerRight_assoc, quotient_multiplication,
    ← comp_whiskerRight_assoc, quotient_multiplication,
    relπ_associator_hom_assoc, relπ_whiskerLeft_assoc, quotient_multiplication,
    ← MonoidalCategory.whiskerLeft_comp_assoc, quotient_multiplication,
    MonObj.mul_assoc]

instance carrierMonObj : MonObj (carrier f) where
  one := unit f
  mul := multiplication f
  one_mul := unit_multiplication f
  mul_one := multiplication_unit f
  mul_assoc := multiplication_assoc f

instance carrierComm : IsCommMonObj (carrier f) where
  mul_comm := by
    refine Mod.hom_ext _ _ (relπ_hom_ext R ?_)
    change relπ R (carrier f) (carrier f) ≫
        (relBraidHom R (carrier f) (carrier f)).hom ≫ (multiplication f).hom =
      relπ R (carrier f) (carrier f) ≫ (multiplication f).hom
    rw [relπ_relBraidHom_assoc, quotient_multiplication, IsCommMonObj.mul_comm]

end StableAdams.EilenbergMacLaneRingSpectrum.AlgebraUnder
