module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.NerveMarkingAdjunct
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.FreePairInvariance
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.HomMapMono
import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.AugmentationWeakEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `σ_C` is weak on the marked homs `𝔖 N W ⊆ 𝔖 N C → R_• W`
-/

open CategoryTheory Simplicial Opposite SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair

open StableAdams.SectionedFibrationClassification.Binerve (T lid lcomp)
open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison
  StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
  StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.SLocU StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- `R(incl)` on marked homs, `R_• WC(x, y) → R_• W(x, y)`. -/
abbrev rMapRel := DegreewiseHammockInvariance.HamInv.markedSFun (relSF (rMap (wInclC X W)) (rMap_markW X W))

/-- The comparison of the constant marked homs `WC(x, y) → W(x, y)`. -/
def cWC (a b : RC (WC X W)) :
    DegreewiseHammockInvariance.HamInv.mHom (DegreewiseHammockInvariance.HamInv.constMarking (B := ((WC X W) : Type u)) ⊤) id a b ⟶
      DegreewiseHammockInvariance.HamInv.mHom (DegreewiseHammockInvariance.HamInv.constMarking (B := (X : Type u)) W) id
        ((rMap (wInclC X W)).obj a) ((rMap (wInclC X W)).obj b) where
  app _ := TypeCat.ofHom fun f => ⟨f.1.hom, f.1.property⟩
  naturality _ _ _ := rfl

lemma cWC_bij (a b : RC (WC X W)) (k : SimplexCategoryᵒᵖ) : Function.Bijective ((cWC X W a b).app k) := by
  refine ⟨fun f g h => ?_, fun g => ⟨⟨⟨g.1, g.2⟩, trivial⟩, rfl⟩⟩
  have h' := congrArg Subtype.val h
  exact Subtype.ext (WideSubcategory.hom_ext (P := W) h')

lemma rMapRel_weak (a b : RC (WC X W)) :
    SSetW.IsWeakEquivalence ((rMapRel X W).app a b) := by
  have hsq : (rMapRel X W).app a b ≫
      (DegreewiseHammockInvariance.HamInv.markedSFun (FreeResolutionHammockComparison.AugW.epsR X W)).app _ _ =
      (DegreewiseHammockInvariance.HamInv.markedSFun (FreeResolutionHammockComparison.AugW.epsR (WC X W) ⊤)).app a b ≫ cWC X W a b := by
    ext k f
    apply Subtype.ext
    exact evalH_homAtMap (wInclC X W) f.1
  refine SSetW.IsWeakEquivalence.of_comp_left (FreeResolutionHammockComparison.AugW.weak_epsR_marked X W _ _) ?_
  rw [hsq]
  exact (FreeResolutionHammockComparison.AugW.weak_epsR_marked (WC X W) ⊤ a b).comp
    (FreeResolutionHammockComparison.AugW.weak_of_bijective_app _ (cWC_bij X W a b))

/-- `𝔖 N W(a', b') ≅ markN(a, b)`, through `𝔖(iW)`. -/
def isoN (a' b' : (nerve (WC X W)) _⦋0⦌) :
    (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk a' : Rig (nerve (WC X W))) (Rig.mk b')) ⟶
      DegreewiseHammockInvariance.HamInv.mHom (markN X W) id (ForgetEnrichment.of SSet.{u} (Rig.mk ((iW X W).app _ a')))
        (ForgetEnrichment.of SSet.{u} (Rig.mk ((iW X W).app _ b'))) where
  app k := TypeCat.ofHom fun w => ⟨((rigMap (iW X W)).map (Rig.mk a') (Rig.mk b')).app k w,
    markLq_rigMap (i := iW X W) (q := k.unop.len) a' b' w⟩
  naturality k k' θ := by
    ext w
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom (((rigMap (iW X W)).map (Rig.mk a') (Rig.mk b')).naturality θ) w)

lemma isoN_bij (a' b' : (nerve (WC X W)) _⦋0⦌) (k : SimplexCategoryᵒᵖ) :
    Function.Bijective ((isoN X W a' b').app k) := by
  constructor
  · intro w w' h
    have hm := HomwiseAnodyneRigidification.mono_app_aux (iW X W) a' b' k.unop.len
    rw [mono_iff_injective] at hm
    exact hm (congrArg Subtype.val h)
  · intro f
    obtain ⟨w, hw⟩ := markLq_lift (i := iW X W) (q := k.unop.len)
      (f.1 : mkO (nerve X) k.unop.len ((iW X W).app _ a') ⟶ mkO (nerve X) k.unop.len ((iW X W).app _ b'))
      f.2
    exact ⟨w, Subtype.ext hw⟩

/-- The (trivially) marked homs of `R_• WC`. -/
def jWC (a b : RC (WC X W)) :
    SimplicialCategory.sHom a b ⟶ DegreewiseHammockInvariance.HamInv.mHom (markR (WC X W) ⊤) id a b where
  app k := TypeCat.ofHom fun f => ⟨f, mark_top X W (k.unop.len + 1) _⟩
  naturality _ _ _ := rfl

lemma jWC_bij (a b : RC (WC X W)) (k : SimplexCategoryᵒᵖ) : Function.Bijective ((jWC X W a b).app k) :=
  ⟨fun _ _ h => congrArg Subtype.val h, fun g => ⟨g.1, rfl⟩⟩

/-- **`σ_C` is weak on the marked homs.** -/
theorem markedSF_weak (a b : RigS (nerve X)) :
    SSetW.IsWeakEquivalence
      ((DegreewiseHammockInvariance.HamInv.markedSFun (relSF (AdjunctDwyerKanEquivalence.sigmaAdj X) (markF_markN X W))).app a b) := by
  obtain ⟨x0⟩ := a
  obtain ⟨y0⟩ := b
  obtain ⟨a', rfl⟩ := iW_surj0 X W x0
  obtain ⟨b', rfl⟩ := iW_surj0 X W y0
  have hsq : isoN X W a' b' ≫
      (DegreewiseHammockInvariance.HamInv.markedSFun (relSF (AdjunctDwyerKanEquivalence.sigmaAdj X) (markF_markN X W))).app _ _ =
      (AdjunctDwyerKanEquivalence.sigmaAdj (WC X W)).map (ForgetEnrichment.of SSet.{u} (Rig.mk a'))
        (ForgetEnrichment.of SSet.{u} (Rig.mk b')) ≫ jWC X W _ _ ≫ (rMapRel X W).app _ _ := by
    ext k w
    apply Subtype.ext
    exact eq_of_heq (fmap_heq_of_eq (rigS_iW_sigma X W) (ForgetEnrichment.of SSet.{u} (Rig.mk a'))
      (ForgetEnrichment.of SSet.{u} (Rig.mk b')) (m := k) w)
  refine SSetW.IsWeakEquivalence.of_comp_right
    (FreeResolutionHammockComparison.AugW.weak_of_bijective_app _ (isoN_bij X W a' b')) ?_
  refine (congrArg SSetW.IsWeakEquivalence hsq).mpr ?_
  exact (AdjunctDwyerKanEquivalence.sigmaAdj_weak (WC X W) _ _).comp
    ((FreeResolutionHammockComparison.AugW.weak_of_bijective_app _ (jWC_bij X W _ _)).comp (rMapRel_weak X W _ _))

end StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
