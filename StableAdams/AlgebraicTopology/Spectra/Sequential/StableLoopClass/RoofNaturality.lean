module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.RoofMap
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.FundamentalGroupEquiv
import Mathlib.CategoryTheory.Shift.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.BasedLoop
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.StageClassColimit
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.UnitStableEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.SphereGenerator.SuspensionClass
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.FundamentalGroupEquivAtBasepoint
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.MappingTorusLoopClass StableAdams.LevelToStableHomotopyGroup StableAdams.SequentialMappingCone.OrderedStableSuspension
open scoped Topology.Homotopy

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

theorem stableTrace_roof {D E F : Spectrum.{1}}
    (left : D ⟶ E) (right : D ⟶ F) (hl : IsStableWeakEquivalence left)
    {x : realizedZero D} (z : Path x x) :
    stableHomotopyGroupHoMap 1 (roofMap left right hl)
      (stableTrace E (z.map (realMap left 0).f.continuous)) =
      stableTrace F (z.map (realMap right 0).f.continuous) := by
  refine (congrArg (stableHomotopyGroupHoMap 1 (roofMap left right hl))
    (stableTrace_map left z).symm).trans ?_
  exact (ConcreteCategory.congr_hom (stableHomotopyGroupHoMap_roof 1 left right hl)
    (stableTrace D z)).trans (stableTrace_map right z)

theorem stableTrace_at_zero_eq {E : Spectrum.{1}} (hE : E.IsOmegaSpectrum)
    (z : Path (E.rb 0) (E.rb 0)) :
    stableTrace E z =
      stableFundamentalGroupAt hE (E.rb 0) (Additive.ofMul (FundamentalGroup.fromPath ⟦z⟧)) := by
  rw [stableFundamentalGroupAt_zero, stableTrace_based]
  let a : HomotopyGroup (Fin 1) (realizedZero E) (E.rb 0) :=
    ⟦(genLoopEquivOfUnique (Fin 1)).symm z⟧
  have ha : HomotopyGroup.pi1MulEquivFundamentalGroup.symm (FundamentalGroup.fromPath ⟦z⟧) = a := by
    apply HomotopyGroup.pi1MulEquivFundamentalGroup.injective
    rw [MulEquiv.apply_symm_apply]
    change FundamentalGroup.fromPath ⟦z⟧ = FundamentalGroup.fromPath
      ⟦genLoopEquivOfUnique (Fin 1) ((genLoopEquivOfUnique (Fin 1)).symm z)⟧
    rw [Equiv.apply_symm_apply]
  have hr : stableFundamentalGroupZeroEquiv hE (Additive.ofMul (FundamentalGroup.fromPath ⟦z⟧)) =
      OmegaSpectrumReplacement.ιS 1 E 0 (E.suspMap 0 1 a) :=
    congrArg (OmegaSpectrumReplacement.ιS 1 E 0 ∘ E.suspMap 0 1) ha
  rw [hr]
  change levelToOrdered E 0 1 a = _
  unfold levelToOrdered
  rw [StableAdams.SphereSpectrumGenerator.tailLeg_original]
  change stageClass E 1 2 1 (by decide)
    (Additive.ofMul (E.suspMap 1 2 (E.suspMap 0 1 a))) = _
  have hs := ConcreteCategory.congr_hom (stageClass_step E 1 1 0 (by decide))
    (Additive.ofMul (E.suspMap 0 1 a))
  change stageClass E 1 2 1 (by decide)
    (Additive.ofMul (E.suspMap 1 2 (E.suspMap 0 1 a))) =
      stageClass E 1 1 0 (by decide) (Additive.ofMul (E.suspMap 0 1 a)) at hs
  exact hs.trans (ConcreteCategory.congr_hom (stageClass_standard E 1 0)
    (Additive.ofMul (E.suspMap 0 1 a)))

end StableAdams.PLocalStableAdamsConjecture
