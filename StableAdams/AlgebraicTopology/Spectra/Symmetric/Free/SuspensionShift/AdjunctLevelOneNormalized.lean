module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.SmashCofibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureSquare
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.Adjunct
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory MonoidalCategory
set_option maxHeartbeats 100000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab
attribute [-instance] CategoryTheory.catToReflQuiver

theorem oneSucc_transport (P : ℕ → Prop) (h : P (1 + 1)) : P 2 := h

theorem normalized_one_adjunct (K : PointedSSet.{0}) (E : SymmetricSpectrum)
    (f : (freeSpectrum 1).obj K ⟶ E) :
    (freeSpectrumAdj 2).homEquiv (PointedSSet.circle ⊗ K) E (lamK 1 K ≫ f) =
      PointedSSet.circle ◁ ((freeSpectrumAdj 1).homEquiv K E f) ≫ circStruct E 1 := by
  have h := oneSucc_transport
    (fun n => ∀ (g : (freeSpectrum n).obj (PointedSSet.circle ⊗ K) ⟶ E),
      HEq g (lamK 1 K ≫ f) →
      HEq ((freeSpectrumAdj n).homEquiv (PointedSSet.circle ⊗ K) E g)
        (PointedSSet.circle ◁ ((freeSpectrumAdj 1).homEquiv K E f) ≫ circStruct E 1))
    (by
      intro g hg
      cases eq_of_heq hg
      exact heq_of_eq (lamK_adjunct 1 K E f))
  exact eq_of_heq (h _ (HEq.rfl))

end StableAdams.EilenbergMacLanePiZero
