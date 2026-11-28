module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanHomotopyGroup
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.LeftBousfieldLocalization
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.LevelToStable
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.FreeZero
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory MonoidalCategory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SmashingLocalization StableAdams.LevelToStableHomotopyGroup StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) (A : PtSSet.{0})
private abbrev E := (Lfree 0).obj A
private abbrev C := StableAdams.SmashingLocalization.Lc p (E A)
private abbrev q (j : ℕ) := orderedDegree 0 j

def positiveFreeZeroCentralUnit : A ⟶ (Rlev 0).obj (C p A) :=
  (adjN 0).unit.app A ≫ (Rlev 0).map (centralUnit p (E A))

def positiveFreeZeroStabilize (j : ℕ) (x : hπ j (rp A)) : (piSeq (q j)).obj (E A) :=
  levelToOrdered (forgetSeq.obj (E A)) 0 j (hπMap j (rmap ((adjN 0).unit.app A)) x)

private theorem hgIso {B : PtSSet.{0}} (e : A ≅ B) (j : ℕ) :
    Function.Bijective (hπMap j (rmap e.hom)) := by
  let h (T : PtSSet.{0}) (x : hπ j (rp T)) : hπMap j (rmap (𝟙 T)) x = x := by
    have hId : rmap (𝟙 T) = 𝟙 (rp T) := by
      apply PtTop.hom_ext
      change (SSet.toTop.map (PtSSet.toSSet.map (𝟙 T))).hom = _
      rw [PtSSet.toSSet.map_id, SSet.toTop.map_id]
      rfl
    rw [hId]
    exact hπMap_id j _ x
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨hπMap j (rmap e.inv), ?_, ?_⟩
  · intro x
    rw [← hπMap_comp, ← rmap_comp, e.hom_inv_id, h]
  · intro x
    rw [← hπMap_comp, ← rmap_comp, e.inv_hom_id, h]

theorem positiveFreeZeroStabilize_bijective_iff (j : ℕ) :
    Function.Bijective (positiveFreeZeroStabilize A j) ↔
    Function.Bijective (levelToOrdered (forgetSeq.obj (E A)) 0 j) := by
  let _ := FreeZeroUnit.adjN_unit_isIso A
  exact Function.Bijective.of_comp_iff _ (hgIso A (asIso ((adjN 0).unit.app A)) j)

end StableAdams.EvenPicardSpectrum.MayRectification
