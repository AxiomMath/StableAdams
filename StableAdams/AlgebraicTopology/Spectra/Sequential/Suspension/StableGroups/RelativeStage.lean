module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.StageTransition
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.CubeTransposition
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Set Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension

open StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderSpanComparison StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.MV StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

variable {A B C D : Spectrum.{u}}

abbrev relStage (f : A ⟶ B) (n t k : ℕ) :=
  Additive (π_rel (t + 3) ((realPtSp B n).iter k).X
    (range ((gHom f n).iter k).1) (ptR ((gHom f n).iter k)))

def relStageStep (f : A ⟶ B) (n t k : ℕ) :
    relStage f n t k →+ relStage f n (t + 1) (k + 1) :=
  (RelHomotopyGroup.mapHom (t + 2) (ιA f n k)).toAdditive.comp
    (sRelHom (a := ptR ((gHom f n).iter k)) (t + 1)).toAdditive

def relStageJ (f : A ⟶ B) (n t k : ℕ) : triObj B n (t + 1) k →+ relStage f n t k :=
  (RelHomotopyGroup.jStarHom (t + 1) _ _ (ptR ((gHom f n).iter k))).toAdditive

theorem relStageJ_step (f : A ⟶ B) (n t k : ℕ) (z : triObj B n (t + 1) k) :
    relStageJ f n (t + 1) (k + 1) (sStep B n (t + 1) k z) =
      -relStageStep f n t k (relStageJ f n t k z) := by
  have hs := jStarHom_comp_sAbsHom_additive (A := range ((gHom f n).iter k).1)
    (a := ptR ((gHom f n).iter k)) (t + 1) z.toMul
  have hh := congrArg (RelHomotopyGroup.mapHom (t + 2) (ιA f n k)).toAdditive hs
  rw [map_neg] at hh
  refine Eq.trans ?_ hh
  induction z using Additive.rec with | _ z => ?_
  induction z using Quotient.inductionOn with | h p => rfl

def relStageE (fi : A ⟶ B) (fg : A ⟶ C) (fi' : C ⟶ D) (fg' : B ⟶ D)
    (hw : fi ≫ fg' = fg ≫ fi') (n t k : ℕ) :
    relStage fi n t k →+ relStage fi' n t k :=
  (eRel t (eS fi fg fi' fg' hw n k)).toAdditive

theorem relStageE_step (fi : A ⟶ B) (fg : A ⟶ C) (fi' : C ⟶ D) (fg' : B ⟶ D)
    (hw : fi ≫ fg' = fg ≫ fi') (n t k : ℕ) (b : relStage fi n t k) :
    relStageE fi fg fi' fg' hw n (t + 1) (k + 1) (relStageStep fi n t k b) =
      relStageStep fi' n t k (relStageE fi fg fi' fg' hw n t k b) := by
  change Additive.ofMul (RelHomotopyGroup.mapHom (t + 2) (eS fi fg fi' fg' hw n (k + 1))
    (RelHomotopyGroup.mapHom (t + 2) (ιA fi n k) (sRelHom (t + 1) b.toMul))) = _
  rw [← MonoidHom.comp_apply, RelHomotopyGroup.mapHom_comp,
    eS_susp_sq, ← RelHomotopyGroup.mapHom_comp, MonoidHom.comp_apply]
  have hn := DFunLike.congr_fun (sRelHom_natural (t + 1) (eS fi fg fi' fg' hw n k)) b.toMul
  exact congrArg (fun x ↦ Additive.ofMul (RelHomotopyGroup.mapHom (t + 2) (ιA fi' n k) x)) hn

def relStageBoundary (f : A ⟶ B) [∀ n, Mono (PtSSet.toSSet.map (f.f n))]
    (n t k : ℕ) : relStage f n t k →+ triObj A n t k :=
  (φA f n k (t + 1)).symm.toAddMonoidHom.comp
    (RelHomotopyGroup.bdHom (t + 1) _ _ (ptR ((gHom f n).iter k))).toAdditive

theorem relStageBoundary_step (f : A ⟶ B) [∀ n, Mono (PtSSet.toSSet.map (f.f n))]
    (n t k : ℕ) (b : relStage f n t k) :
    relStageBoundary f n (t + 1) (k + 1) (relStageStep f n t k b) =
      sStep A n t k (relStageBoundary f n t k b) := by
  apply (φA f n (k + 1) (t + 2)).injective
  change (φA f n (k + 1) (t + 2)) ((φA f n (k + 1) (t + 2)).symm
    (Additive.ofMul (RelHomotopyGroup.bdHom (t + 2) _ _ _
      (relStageStep f n t k b).toMul))) = _
  rw [AddEquiv.apply_symm_apply]
  have hb := DFunLike.congr_fun (RelHomotopyGroup.bdHom_comp_mapHom (t + 2) (ιA f n k))
    (sRelHom (t + 1) b.toMul)
  have hs := DFunLike.congr_fun (bdHom_comp_sRelHom (a := ptR ((gHom f n).iter k))
    (t + 1)) b.toMul
  have hp := φA_sAbs f n k t (relStageBoundary f n t k b).toMul
  have hw : φIso (αS f n k) (isEmbedding_αS f n k) (t + 1)
      (relStageBoundary f n t k b).toMul =
      RelHomotopyGroup.bdHom (t + 1) _ _ (ptR ((gHom f n).iter k)) b.toMul :=
    (φIso (αS f n k) (isEmbedding_αS f n k) (t + 1)).apply_symm_apply _
  rw [hw] at hp
  change Additive.ofMul _ = Additive.ofMul _
  apply congrArg Additive.ofMul
  exact hb.trans ((congrArg (fA (t + 2) (ιA f n k)) hs).trans hp)

end StableAdams.SequentialMappingCone.OrderedStableSuspension
