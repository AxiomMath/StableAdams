module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.SmashCofibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureSquare
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.AdjunctLevelZero
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory MonoidalCategory
set_option maxHeartbeats 100000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab
attribute [-instance] CategoryTheory.catToReflQuiver

theorem zeroSucc_transport (P : ℕ → Prop) (h : P (0 + 1)) : P 1 := h

theorem normalized_zero_adjunct (E : SymmetricSpectrum)
    (f : (freeSpectrum 0).obj (𝟙_ PointedSSet.{0}) ⟶ E) :
    (freeSpectrumAdj 1).homEquiv (PointedSSet.circle ⊗ 𝟙_ PointedSSet.{0}) E
      (lamK 0 (𝟙_ PointedSSet.{0}) ≫ f) =
    PointedSSet.circle ◁ ((freeSpectrumAdj 0).homEquiv (𝟙_ PointedSSet.{0}) E f) ≫
      circStruct E 0 := by
  have h := zeroSucc_transport
    (fun n => ∀ (g : (freeSpectrum n).obj (PointedSSet.circle ⊗ 𝟙_ PointedSSet.{0}) ⟶ E),
      HEq g (lamK 0 (𝟙_ PointedSSet.{0}) ≫ f) →
      HEq ((freeSpectrumAdj n).homEquiv (PointedSSet.circle ⊗ 𝟙_ PointedSSet.{0}) E g)
        (PointedSSet.circle ◁ ((freeSpectrumAdj 0).homEquiv (𝟙_ PointedSSet.{0}) E f) ≫
          circStruct E 0))
    (by
      intro g hg
      cases eq_of_heq hg
      exact heq_of_eq (lamK_zero E f))
  exact eq_of_heq (h _ (HEq.rfl))

end StableAdams.EilenbergMacLanePiZero
