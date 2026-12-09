module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.SequentialLocalization
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Translation
public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.AssociativeNaturality
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.Rectification.FoldAction
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag

universe u

namespace StableAdams.McDuffSegalGroupCompletion

def wLift (B : GammaSpace.{u})
    (v : (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌) :
    (PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 1))) _⦋0⦌ :=
  ((((Rect.extraDeg' (XB B)).s').hom.app (PiSegal.P 1)).app (op ⦋0⦌)).toFun v

theorem zL_wLift (B : GammaSpace.{u})
    (v : (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌) :
    (UniverseGeneralGammaRectification.zL B).app _ (wLift B v) = v := by
  exact congrArg (fun φ => ((φ.hom.app (PiSegal.P 1)).app (op ⦋0⦌)).toFun v)
    (Rect.extraDeg' (XB B)).s'_comp_ε

abbrev wMap {A B : GammaSpace.{u}} (φ : A ⟶ B)
    (w : (PtSSet.toSSet.obj ((WB A).A.obj.obj (PiSegal.P 1))) _⦋0⦌) :
    (PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 1))) _⦋0⦌ :=
  (PtSSet.toSSet.map ((WBmap φ).f.hom.app (PiSegal.P 1))).app _ w

theorem zR_wMap {A B : GammaSpace.{u}} (φ : A ⟶ B)
    (w : (PtSSet.toSSet.obj ((WB A).A.obj.obj (PiSegal.P 1))) _⦋0⦌) :
    (PtSSet.toSSet.map (ABmap φ).f).app _ ((UniverseGeneralGammaRectification.zR A).app _ w) =
      (UniverseGeneralGammaRectification.zR B).app _ (wMap φ w) :=
  (congrArg (fun ψ => ψ.app (op ⦋0⦌) w) (UniverseGeneralGammaRectification.zR_natural φ)).symm

theorem zL_wMap_wLift {A B : GammaSpace.{u}} (φ : A ⟶ B)
    (v : (PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1))) _⦋0⦌) :
    (UniverseGeneralGammaRectification.zL B).app _ (wMap φ (wLift A v)) =
      (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))).app _ v := by
  have h := congrArg (fun ψ => ψ.app (op ⦋0⦌) (wLift A v)) (UniverseGeneralGammaRectification.zL_natural φ)
  refine h.trans ?_
  change (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))).app _
    ((UniverseGeneralGammaRectification.zL A).app _ (wLift A v)) = _
  rw [zL_wLift]

variable (R : Type u) [CommRing R]
variable {A B : GammaSpace.{u}} (hA : A.IsSpecial) (hB : B.IsSpecial) (φ : A ⟶ B)

theorem seqData_rectification_iff
    (w : (PtSSet.toSSet.obj ((WB A).A.obj.obj (PiSegal.P 1))) _⦋0⦌) (q : ℕ) :
    SeqData
      (SSet.homologyMap (GrouplikeOmegaSpectrum.lT ((UniverseGeneralGammaRectification.zR A).app _ w)) (ModuleCat.of R R) q).hom
      (SSet.homologyMap (GrouplikeOmegaSpectrum.lT ((UniverseGeneralGammaRectification.zR B).app _ (wMap φ w))) (ModuleCat.of R R) q).hom
      (SSet.homologyMap (PtSSet.toSSet.map (ABmap φ).f) (ModuleCat.of R R) q).hom ↔
    SeqData
      (actH R A hA ((UniverseGeneralGammaRectification.zL A).app _ w) q).hom
      (actH R B hB ((UniverseGeneralGammaRectification.zL B).app _ (wMap φ w)) q).hom
      (SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) (ModuleCat.of R R) q).hom := by
  refine seqData_iff (eH R A hA q).toLinearEquiv (eH R B hB q).toLinearEquiv
    (fun x => ?_) (fun y => ?_) (fun x => ?_)
  · exact congrArg (fun g => g.hom x) (eH_lT R A hA w q)
  · exact congrArg (fun g => g.hom y) (eH_lT R B hB (wMap φ w) q)
  · exact (congrArg (fun g => g.hom x) (eH_natural R hA hB φ q)).symm

theorem seqData_rectification_vertex_iff
    (v : (PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1))) _⦋0⦌) (q : ℕ) :
    SeqData
      (SSet.homologyMap (GrouplikeOmegaSpectrum.lT ((UniverseGeneralGammaRectification.zR A).app _ (wLift A v))) (ModuleCat.of R R) q).hom
      (SSet.homologyMap (GrouplikeOmegaSpectrum.lT ((PtSSet.toSSet.map (ABmap φ).f).app _
        ((UniverseGeneralGammaRectification.zR A).app _ (wLift A v)))) (ModuleCat.of R R) q).hom
      (SSet.homologyMap (PtSSet.toSSet.map (ABmap φ).f) (ModuleCat.of R R) q).hom ↔
    SeqData (actH R A hA v q).hom
      (actH R B hB ((PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))).app _ v) q).hom
      (SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) (ModuleCat.of R R) q).hom := by
  simpa only [zR_wMap, zL_wLift, zL_wMap_wLift] using
    seqData_rectification_iff R hA hB φ (wLift A v) q

end StableAdams.McDuffSegalGroupCompletion
