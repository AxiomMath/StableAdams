module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.Rectification.Homology
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Translation
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.Rectification.Fold
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag

universe u

namespace StableAdams.McDuffSegalGroupCompletion

variable (R : Type u) [CommRing R] (B : GammaSpace.{u}) (hB : B.IsSpecial)

theorem eH_lT (w₀ : (PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 1))) _⦋0⦌) (q : ℕ) :
    SSet.homologyMap (GrouplikeOmegaSpectrum.lT ((UniverseGeneralGammaRectification.zR B).app _ w₀)) (ModuleCat.of R R) q ≫ (eH R B hB q).hom =
      (eH R B hB q).hom ≫ actH R B hB ((UniverseGeneralGammaRectification.zL B).app _ w₀) q := by
  have iR := isIso_homologyMap_of_weak R (UniverseGeneralGammaRectification.zR B) (UniverseGeneralGammaRectification.zR_weak B hB) q
  have iL := isIso_homologyMap_of_weak R (UniverseGeneralGammaRectification.zL B) (UniverseGeneralGammaRectification.zL_weak B) q
  have iS := isIso_homologyMap_of_weak R (segW B) (weak_segW B hB) q
  have iB := isIso_homologyMap_of_weak R (B.segalMap 2) (hB 2) q
  set T := SSet.homologyMap (inclV _ w₀) (ModuleCat.of R R) q ≫ inv (SSet.homologyMap (segW B) (ModuleCat.of R R) q) ≫
    SSet.homologyMap (labAct (WB B) (FinPt.fold 2)) (ModuleCat.of R R) q with hT
  have hA : SSet.homologyMap (UniverseGeneralGammaRectification.zR B) (ModuleCat.of R R) q ≫ SSet.homologyMap (GrouplikeOmegaSpectrum.lT ((UniverseGeneralGammaRectification.zR B).app _ w₀)) (ModuleCat.of R R) q =
      T ≫ SSet.homologyMap (UniverseGeneralGammaRectification.zR B) (ModuleCat.of R R) q := by
    have e1 := congrArg (fun g => SSet.homologyMap g (ModuleCat.of R R) q) (zR_lT w₀)
    have e2 := congrArg (fun g => SSet.homologyMap g (ModuleCat.of R R) q) (segW_pairR B)
    simp only [SSet.homologyMap_comp] at e1 e2
    have e3 : SSet.homologyMap (pairR B) (ModuleCat.of R R) q ≫ SSet.homologyMap (muHom (AB B)) (ModuleCat.of R R) q =
        inv (SSet.homologyMap (segW B) (ModuleCat.of R R) q) ≫ SSet.homologyMap (labAct (WB B) (FinPt.fold 2)) (ModuleCat.of R R) q ≫
          SSet.homologyMap (UniverseGeneralGammaRectification.zR B) (ModuleCat.of R R) q := by
      rw [IsIso.eq_inv_comp, e2]
    rw [e1, e3, hT]
    simp only [Category.assoc]
  have hB' : SSet.homologyMap (UniverseGeneralGammaRectification.zL B) (ModuleCat.of R R) q ≫ actH R B hB ((UniverseGeneralGammaRectification.zL B).app _ w₀) q =
      T ≫ SSet.homologyMap (UniverseGeneralGammaRectification.zL B) (ModuleCat.of R R) q := by
    have e1 := congrArg (fun g => SSet.homologyMap g (ModuleCat.of R R) q) (zL_inclV w₀)
    have e2 := congrArg (fun g => SSet.homologyMap g (ModuleCat.of R R) q) (segW_zL B)
    have e4 := congrArg (fun g => SSet.homologyMap g (ModuleCat.of R R) q) (zLm_labAct B (FinPt.fold 2))
    simp only [SSet.homologyMap_comp] at e1 e2 e4
    have e3 : SSet.homologyMap (StableAdams.GammaSpaceHomotopyTheory.powMap (UniverseGeneralGammaRectification.zL B) 2) (ModuleCat.of R R) q ≫ inv (SSet.homologyMap (B.segalMap 2) (ModuleCat.of R R) q) =
        inv (SSet.homologyMap (segW B) (ModuleCat.of R R) q) ≫ SSet.homologyMap (zLm B (FinPt.of 2)) (ModuleCat.of R R) q := by
      rw [IsIso.comp_inv_eq, Category.assoc, ← e2, IsIso.inv_hom_id_assoc]
    simp only [actH, hT]
    rw [← Category.assoc, e1, Category.assoc, ← Category.assoc (SSet.homologyMap (StableAdams.GammaSpaceHomotopyTheory.powMap _ 2) (ModuleCat.of R R) q), e3]
    simp only [Category.assoc]
    rw [e4]
  have hA' : SSet.homologyMap (GrouplikeOmegaSpectrum.lT ((UniverseGeneralGammaRectification.zR B).app _ w₀)) (ModuleCat.of R R) q =
      inv (SSet.homologyMap (UniverseGeneralGammaRectification.zR B) (ModuleCat.of R R) q) ≫ T ≫ SSet.homologyMap (UniverseGeneralGammaRectification.zR B) (ModuleCat.of R R) q :=
    (IsIso.eq_inv_comp _).2 hA
  simp only [eH, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc]
  rw [hA', Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, hB']

end StableAdams.McDuffSegalGroupCompletion
