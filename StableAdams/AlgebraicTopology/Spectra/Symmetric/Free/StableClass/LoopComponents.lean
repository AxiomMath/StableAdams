module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLevelGroup
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelZeroStableClass
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLevelGroupNaturality
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLoopNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

set_option maxHeartbeats 600000

noncomputable section

namespace StableAdams.EilenbergMacLanePiZero

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.Qs
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtTop StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.ConnectiveComplexKTheory.HZ

def loopComponents (i : ℕ) (K : PtSSet.{0}) :
    SSet.π₀ (PtSSet.toSSet.obj (inLoop i K)) →
      ZerothHomotopy ((iterLoopFunctor i).obj (rp K)).X :=
  fun x ↦ singularPiZeroEquiv _ (SSet.mapπ₀ (singSSetIso _).hom
    (SSet.mapπ₀ (PtSSet.toSSet.map (chi i K)) x))

theorem loopComponents_transition (E : Spectrum.{0}) (n i : ℕ)
    (x : SSet.π₀ (PtSSet.toSSet.obj (inLoop i (E.E n)))) :
    loopComponents (i + 1) (E.E (n + 1))
      (SSet.mapπ₀ (PtSSet.toSSet.map (inLoopMap i (PtSSet.curryEquiv (E.σ n)))) x) =
    zerothMap ((iterLoopFunctor i).map (E.alphaHom n)).f
      (loopComponents i (E.E n) x) := by
  have h := mapπ₀_square (map_square PtSSet.toSSet (chi_trans E n i)) x
  change SSet.mapπ₀ (PtSSet.toSSet.map (chi (i + 1) (E.E (n + 1))))
      (SSet.mapπ₀ (PtSSet.toSSet.map (inLoopMap i (PtSSet.curryEquiv (E.σ n)))) x) =
    SSet.mapπ₀ (PtSSet.toSSet.map (singMap ((iterLoopFunctor i).map (E.alphaHom n))))
      (SSet.mapπ₀ (PtSSet.toSSet.map (chi i (E.E n))) x) at h
  have h2 := mapπ₀_square
    (singSSetIso_natural ((iterLoopFunctor i).map (E.alphaHom n)))
      (SSet.mapπ₀ (PtSSet.toSSet.map (chi i (E.E n))) x)
  have h3 := singularPiZeroEquiv_naturality
    (TopCat.ofHom ((iterLoopFunctor i).map (E.alphaHom n)).f)
      (SSet.mapπ₀ (singSSetIso _).hom
        (SSet.mapπ₀ (PtSSet.toSSet.map (chi i (E.E n))) x))
  exact (congrArg (fun y ↦ singularPiZeroEquiv _
    (SSet.mapπ₀ (singSSetIso _).hom y)) h).trans
      ((congrArg (singularPiZeroEquiv _) h2).trans h3)

theorem iterLoop_susp_zero (E : Spectrum.{0})
    (x : ZerothHomotopy (rp (E.E 0)).X) :
    zerothIterLoopEquiv 1 (rp (E.E 1))
      (zerothMap (E.alphaHom 0).f x) =
    E.suspMap 0 0 (zerothIterLoopEquiv 0 (rp (E.E 0)) x) := by
  induction x using Quotient.inductionOn with
  | h v => exact (suspMap_zero_pt0 E v).symm

theorem iterLoop_susp_one (E : Spectrum.{0})
    (x : ZerothHomotopy ((iterLoopFunctor 1).obj (rp (E.E 1))).X) :
    zerothIterLoopEquiv 2 (rp (E.E 2))
      (zerothMap ((iterLoopFunctor 1).map (E.alphaHom 1)).f x) =
    E.suspMap 1 1 (zerothIterLoopEquiv 1 (rp (E.E 1)) x) := by
  change PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.loopShiftMulEquiv 0 _
    (zerothIterLoopEquiv 1 (PtTop.loop (rp (E.E 2)))
      (zerothMap ((iterLoopFunctor 1).map (E.alphaHom 1)).f x)) = _
  exact (congrArg (PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.loopShiftMulEquiv 0 _)
    (zerothIterLoopEquiv_natural 1 (E.alphaHom 1) x)).trans
      (congrFun (RelativeCategoryHammocks.suspMap_eq E 1 0)
        (zerothIterLoopEquiv 1 (rp (E.E 1)) x)).symm

end StableAdams.EilenbergMacLanePiZero
