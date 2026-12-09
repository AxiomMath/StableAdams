module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.Rectification.LevelOneZigzag
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.SequentialLocalization
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Rectification
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.Rectification.SequentialLocalization
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.Rectification.Translation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification
open StableAdams.ArithmeticFractureSquare.SerreSingularTransport

namespace StableAdams.McDuffSegalGroupCompletion

open RectifiedBar ActionBar IntegralBar Hofib FibreAcyclic

variable {A B : GammaSpace.{1}} (hA : A.IsSpecial) (hB : B.IsSpecial)
  (hg : StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma.IsGrouplike (GrouplikeOmegaSpectrum.spB B hB)) (φ : A ⟶ B)

include hA hB hg

theorem fibre_acyclic_of_rectified_seqData (ℓ : (sMon (AB A)).obj (op ⦋0⦌))
    (hS : ∀ q, SeqData (SSet.homologyMap (rTr ℓ).g liftedIntegerCoefficient q).hom
      (SSet.homologyMap (rTrVia (sMonMap (ABmap φ)) ℓ).g liftedIntegerCoefficient q).hom
      (SSet.homologyMap (kVia (sMonMap (ABmap φ))).g liftedIntegerCoefficient q).hom)
    (x : SSet.toTop.obj (PtSSet.toSSet.obj (A.nablaLevel 1))) :
    TAcyclic (fiberTop
      (endpointTop (RestrictedEndRoofComparison.rz (PtSSet.toSSet.map (GammaSpace.nablaLevelMap φ 1))))
      (RestrictedEndRoofComparison.rz (PtSSet.toSSet.map (GammaSpace.nablaLevelMap φ 1)) x)) := by
  have hR := GrouplikeOmegaSpectrum.rInv_AB B hB hg
  refine tAcyclic_hofib_nablaOne φ hA hB ℓ (weak_lTr_sMon hR)
    (quasiIso_rTrVia _ hR ℓ) (fun q y => ?_) (fun q y y' h => ?_) x
  · obtain ⟨k, y, hy⟩ := (hS q).2.2.1 y
    exact ⟨k, y, (Module.End.pow_apply _ k _).symm.trans hy⟩
  · obtain ⟨k, hk⟩ := (hS q).2.2.2 y y' h
    exact ⟨k, (Module.End.pow_apply _ k y).symm.trans
      (hk.trans (Module.End.pow_apply _ k y'))⟩

theorem fibre_acyclic_of_fold_seqData
    (v : (PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1))) _⦋0⦌)
    (hS : ∀ q, SeqData (actH (ULift.{1} ℤ) A hA v q).hom
      (actH (ULift.{1} ℤ) B hB ((PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))).app _ v) q).hom
      (SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1)))
        liftedIntegerCoefficient q).hom)
    (x : SSet.toTop.obj (PtSSet.toSSet.obj (A.nablaLevel 1))) :
    TAcyclic (fiberTop
      (endpointTop (RestrictedEndRoofComparison.rz (PtSSet.toSSet.map (GammaSpace.nablaLevelMap φ 1))))
      (RestrictedEndRoofComparison.rz (PtSSet.toSSet.map (GammaSpace.nablaLevelMap φ 1)) x)) := by
  apply fibre_acyclic_of_rectified_seqData hA hB hg φ
    ((UniverseGeneralGammaRectification.zR A).app _ (wLift A v)) ?_ x
  intro q
  exact (seqData_rectification_vertex_iff (ULift.{1} ℤ) hA hB φ v q).2 (hS q)

end StableAdams.McDuffSegalGroupCompletion
