module

public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensor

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

def carrier : Mod C R :=
  letI : ModObj A A := ModObj.regular A
  letI : ModObj R A := Mod.scalarRestriction f A
  ⟨A⟩

instance carrierUnderlyingMonObj : MonObj (carrier f).X :=
  inferInstanceAs (MonObj A)

instance carrierUnderlyingComm : IsCommMonObj (carrier f).X :=
  inferInstanceAs (IsCommMonObj A)

theorem carrier_action : sm R (carrier f).X = f ▷ A ≫ μ := rfl

theorem carrier_right_action :
    (β_ A R).hom ≫ sm R (carrier f).X = A ◁ f ≫ μ := by
  change (β_ A R).hom ≫ f ▷ A ≫ μ = A ◁ f ≫ μ
  rw [← braiding_naturality_right_assoc, IsCommMonObj.mul_comm]

theorem multiplication_balanced :
    ((β_ (carrier f).X R).hom ≫ sm R (carrier f).X) ▷ (carrier f).X ≫ μ =
      (α_ (carrier f).X R (carrier f).X).hom ≫
        (carrier f).X ◁ sm R (carrier f).X ≫ μ := by
  change ((β_ A R).hom ≫ f ▷ A ≫ μ) ▷ A ≫ μ =
    (α_ A R A).hom ≫ A ◁ (f ▷ A ≫ μ) ≫ μ
  rw [← braiding_naturality_right_assoc, IsCommMonObj.mul_comm,
    comp_whiskerRight_assoc, MonObj.mul_assoc, associator_naturality_middle_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc]

def multiplication : carrier f ⊗ carrier f ⟶ carrier f :=
  homMk R (relDesc R μ (multiplication_balanced f)) (by
    refine (cancel_epi (R ◁ relπ R (carrier f) (carrier f))).1 ?_
    change R ◁ relπ R (carrier f) (carrier f) ≫
        sm R (carrier f ⊗ carrier f).X ≫ relDesc R μ (multiplication_balanced f) =
      R ◁ relπ R (carrier f) (carrier f) ≫
        R ◁ relDesc R μ (multiplication_balanced f) ≫ sm R (carrier f).X
    rw [whiskerLeft_relπ_sm_assoc, relπ_relDesc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, relπ_relDesc]
    change (α_ R A A).inv ≫ (f ▷ A ≫ μ) ▷ A ≫ μ = R ◁ μ ≫ f ▷ A ≫ μ
    rw [comp_whiskerRight_assoc, MonObj.mul_assoc,
      associator_naturality_left_assoc, Iso.inv_hom_id_assoc,
      ← whisker_exchange_assoc])

@[reassoc]
theorem quotient_multiplication :
    relπ R (carrier f) (carrier f) ≫ (multiplication f).hom = μ :=
  relπ_relDesc R _ (multiplication_balanced f)

def unit : 𝟙_ (Mod C R) ⟶ carrier f :=
  homMk R f (by
    change μ ≫ f = R ◁ f ≫ f ▷ A ≫ μ
    rw [IsMonHom.mul_hom, tensorHom_def', Category.assoc])

theorem unit_hom : (unit f).hom = f := rfl

end StableAdams.EilenbergMacLaneRingSpectrum.AlgebraUnder
