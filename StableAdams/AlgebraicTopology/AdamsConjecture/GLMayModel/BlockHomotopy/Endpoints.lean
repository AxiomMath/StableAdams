module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.Objects
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.FamilyHomotopyComp
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The block homotopy HU and its endpoints

For a pointed `d`, a grade `I`, `s ≠ 0` with nonempty preimage, and the block `T_s`:

* `continuous_GSig_ob`, `continuous_GSig_mor`: the moving functor `σ ↦ G_σ` is jointly continuous;
* `hcU`: the conjugated family `conjFun G_σ aU ⇒ G_σ` is jointly continuous (`famNatCont_conj`);
* **`HU`** `:= uliftHtpy (famNatHomotopy hcU)`, the homotopy of `clause3HC_glDiskRigidSections_of_secCyl`;
* **`HU_ι₀`**: `ι₀ ≫ HU = L ≫ tgtCmp` (`conjU_zero`, `mayU_end`);
* **`HU_ι₁`**: `ι₁ ≫ HU = mayRigNat ≫ ulift L` (`GSig_one`, `rigU_end`).
-/

open CategoryTheory MonoidalCategory Simplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification.GradedTPC
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop StableAdams.ArithmeticFractureSquare.FdCoord
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.AlgebraicPermutativeCategories.BlockPres

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) {s : Fin (n + 1)} (hs : s ≠ 0)
  (hne : ∃ t, t ≠ 0 ∧ d.toFun t = s)

theorem continuous_GSig_ob :
    Continuous fun p : unitInterval × (actDR I (blockRS d s)).actionCat.Ob => (GSig d I hs p.1).obMap p.2 :=
  (continuous_updOb (s.pred hs)).comp (((rigU d I hs).continuous_obMap.comp continuous_snd).prodMk
    (continuous_phiS d I hs))

theorem continuous_GSig_mor :
    Continuous fun p : unitInterval × (actDR I (blockRS d s)).actionCat.Mor =>
      (show _ × _ from (GSig d I hs p.1).morMap p.2) :=
  ((continuous_updOb (s.pred hs)).comp
    (((rigU d I hs).continuous_obMap.comp ((actDR I (blockRS d s)).actionCat.continuous_src.comp continuous_snd)).prodMk
      ((continuous_phiS d I hs).comp (continuous_fst.prodMk
        ((actDR I (blockRS d s)).actionCat.continuous_src.comp continuous_snd))))).prodMk
    ((continuous_lab _).comp ((rigU d I hs).continuous_morMap.comp continuous_snd))

/-- The conjugated family of HU is jointly continuous. -/
theorem hcU : FamNatCont (fun t => conjFun (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}) (GSig d I hs t)
      (aU d I hs hne) (continuous_aU d I hs hne)) (fun t => GSig d I hs t)
      (fun t => conjTrans (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}) (GSig d I hs t) (aU d I hs hne)
        (continuous_aU d I hs hne)) :=
  famNatCont_conj _ (fun t => GSig d I hs t) (aU d I hs hne) (continuous_aU d I hs hne)
    (continuous_GSig_ob d I hs) (continuous_GSig_mor d I hs)

/-- **The block homotopy HU.** -/
def HU : (glMayF I).obj (blockRS d s) ⊗ Δ[1] ⟶ (rigData d I hs).ulift.E :=
  uliftHtpy (famNatHomotopy (hcU d I hs hne))

set_option maxHeartbeats 4000000 in
theorem HU_ι₀ : SSet.ι₀ ≫ HU d I hs hne = (glMayData d I (blockRS d s)).L ≫ tgtCmp d I hs hne := by
  refine (uliftHtpy_ι₀ _).trans ?_
  rw [mayU_end]
  exact congrArg (fun F => SSet.uliftFunctor.{1, 0}.map (ContArrowFunctor.singNerveMap F)) (conjU_zero d I hs hne)

set_option maxHeartbeats 4000000 in
theorem HU_ι₁ : SSet.ι₁ ≫ HU d I hs hne = (mayRigNat I).app (blockRS d s) ≫ (rigData d I hs).ulift.L :=
  (uliftHtpy_ι₁ _).trans ((congrArg (fun F => SSet.uliftFunctor.{1, 0}.map (ContArrowFunctor.singNerveMap F))
    (GSig_one d I hs)).trans (rigU_end d I hs).symm)

end StableAdams.SectionedFibrationClassification.FracQ
