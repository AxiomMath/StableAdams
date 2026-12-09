module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Translation
public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.Associative
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag

universe u

namespace StableAdams.McDuffSegalGroupCompletion

variable (B : GammaSpace.{u})

def segW : PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 2)) ⟶
    SSetPow (PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 1))) 2 where
  app k := TypeCat.ofHom fun w i => (labAct (WB B) (FinPt.proj 2 i)).app k w
  naturality k l θ := by
    ext w
    funext i
    exact ConcreteCategory.congr_hom ((labAct (WB B) (FinPt.proj 2 i)).naturality θ) w

lemma segW_zL : segW B ≫ StableAdams.GammaSpaceHomotopyTheory.powMap (UniverseGeneralGammaRectification.zL B) 2 = zLm B (FinPt.of 2) ≫ B.segalMap 2 := by
  ext k w
  funext i
  exact congrArg (fun φ => φ.app k w) (zLm_labAct B (FinPt.proj 2 i))

theorem weak_segW (hB : B.IsSpecial) : SSetW.IsWeakEquivalence (segW B) := by
  have h2 : SSetW.IsWeakEquivalence (zLm B (FinPt.of 2)) := Rect.epsD_weak (XB B) (PiSegal.P 2)
  refine SSetW.IsWeakEquivalence.of_comp_left (StableAdams.GammaSpaceHomotopyTheory.isWeakEquivalence_powMap (UniverseGeneralGammaRectification.zL_weak B) 2) ?_
  rw [segW_zL]
  exact h2.comp (hB 2)

def pairR : SSetPow (PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 1))) 2 ⟶ U (AB B) ⊗ U (AB B) :=
  lift
    ({ app := fun k => TypeCat.ofHom fun z => (UniverseGeneralGammaRectification.zR B).app k (z 0)
       naturality := fun k l θ => by
         ext z
         exact ConcreteCategory.congr_hom ((UniverseGeneralGammaRectification.zR B).naturality θ) (z 0) })
    ({ app := fun k => TypeCat.ofHom fun z => (UniverseGeneralGammaRectification.zR B).app k (z 1)
       naturality := fun k l θ => by
         ext z
         exact ConcreteCategory.congr_hom ((UniverseGeneralGammaRectification.zR B).naturality θ) (z 1) })

lemma segW_pairR : segW B ≫ pairR B ≫ muHom (AB B) = labAct (WB B) (FinPt.fold 2) ≫ UniverseGeneralGammaRectification.zR B := by
  rw [UniverseGeneralGammaRectification.zR_fold]
  rfl

variable {B} in
lemma zR_lT (w₀ : (PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 1))) _⦋0⦌) :
    UniverseGeneralGammaRectification.zR B ≫ GrouplikeOmegaSpectrum.lT ((UniverseGeneralGammaRectification.zR B).app _ w₀) = inclV _ w₀ ≫ pairR B ≫ muHom (AB B) := by
  ext k x
  change mul (GrouplikeOmegaSpectrum.dg k ((UniverseGeneralGammaRectification.zR B).app _ w₀)) ((UniverseGeneralGammaRectification.zR B).app k x) =
    mul ((UniverseGeneralGammaRectification.zR B).app k ((PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 1))).map
      (SimplexCategory.const k.unop ⦋0⦌ 0).op w₀)) ((UniverseGeneralGammaRectification.zR B).app k x)
  congr 1
  exact (ConcreteCategory.congr_hom ((UniverseGeneralGammaRectification.zR B).naturality (SimplexCategory.const k.unop ⦋0⦌ 0).op) w₀).symm

variable {B} in
lemma zL_inclV (w₀ : (PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 1))) _⦋0⦌) :
    UniverseGeneralGammaRectification.zL B ≫ inclV _ ((UniverseGeneralGammaRectification.zL B).app _ w₀) = inclV _ w₀ ≫ StableAdams.GammaSpaceHomotopyTheory.powMap (UniverseGeneralGammaRectification.zL B) 2 := by
  ext k x
  funext i
  fin_cases i
  · exact (ConcreteCategory.congr_hom ((UniverseGeneralGammaRectification.zL B).naturality (SimplexCategory.const k.unop ⦋0⦌ 0).op) w₀).symm
  · rfl


end StableAdams.McDuffSegalGroupCompletion
