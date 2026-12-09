module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.Objects
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.MaySideRetraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The moving families of HU after the target retraction

For a pointed `d`, a grade `I`, `s ≠ 0` with nonempty preimage, and the block `T_s`:

* coordinate formulas (`rfl`): `retrF_ob_snd`, `retrF_lab`, `GSig_ob_snd`, `GSig_lab`, `conj_ob_snd`, `conj_lab`,
  `rigU_lab_eq`, `rigG_lab_eq`, `cmpDH_lab_low`;
* **`GSig_retr`**: `G_σ ; retr = lower ; rigG` for every `σ`;
* **`conjU_retr`**: `conjFun G_σ aU ; retr = lower ; mayG` for every `σ` (`conjU_zero`, `mayU_retr`);
* `mayU_plus`: the `GL⁺` coordinate of `mayU` is that of `mayG` on the lowered object.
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

section Generic

variable {C : ContArrowCat.{0}} {k : ℕ} {J : Fin k → ℕ} {S R : Finset (Fin k)}

theorem retrF_ob_snd (p : (rigidGL k J S).actionCat.Ob) :
    (show _ × _ from (retrF J S R).obMap p).2 = (show _ × GLPlus k J from p).2 := rfl

theorem retrF_lab (q : (rigidGL k J S).actionCat.Mor) : lab _ ((retrF J S R).morMap q) = lab _ q := rfl

theorem conj_ob_snd (G : ContArrowFunctor C (rigidGL k J S).actionCat) (a : C.Ob → _) (ha : Continuous a)
    (c : C.Ob) : (show _ × _ from (conjFun (rigidGL k J S) G a ha).obMap c).2 =
      (show _ × GLPlus k J from G.obMap c).2 * ((a c).2)⁻¹ := rfl

theorem conj_lab (G : ContArrowFunctor C (rigidGL k J S).actionCat) (a : C.Ob → _) (ha : Continuous a)
    (f : C.Mor) : lab _ ((conjFun (rigidGL k J S) G a ha).morMap f) = a (C.src f) * lab _ (G.morMap f) * (a (C.tgt f))⁻¹ :=
  rfl

end Generic

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) {s : Fin (n + 1)} (hs : s ≠ 0)
  (hne : ∃ t, t ≠ 0 ∧ d.toFun t = s)

abbrev rhoF := retrF (gamI (ptD d.toFun) (rJ I)) {s.pred hs} ∅

theorem GSig_ob_snd (t : unitInterval) (c : (actDR I (blockRS d s)).actionCat.Ob) :
    (show _ × GLPlus n (gamI (ptD d.toFun) (rJ I)) from (GSig d I hs t).obMap c).2 = 1 := rfl

theorem GSig_lab (t : unitInterval) (f : (actDR I (blockRS d s)).actionCat.Mor) :
    lab _ ((GSig d I hs t).morMap f) = lab _ ((rigU d I hs).morMap f) := rfl

theorem rigU_lab_eq (f : (actDR I (blockRS d s)).actionCat.Mor) :
    lab _ ((rigU d I hs).morMap f) =
      (gamGrp (ptD d.toFun) (rJ I) (lab _ ((cmpDHFun I (blockRS d s)).morMap f)).1, 1) := rfl

theorem rigG_lab_eq (f : (actDR I (zeroRS m)).actionCat.Mor) :
    lab _ ((rigG d I).morMap f) = (gamGrp (ptD d.toFun) (rJ I) (lab _ ((cmpDHFun I (zeroRS m)).morMap f)).1, 1) := rfl

theorem cmpDH_lab_low (f : (actDR I (blockRS d s)).actionCat.Mor) :
    (lab _ ((cmpDHFun I (zeroRS m)).morMap ((lowU d I).morMap f))).1 =
      (lab _ ((cmpDHFun I (blockRS d s)).morMap f)).1 := rfl

set_option maxHeartbeats 4000000 in
/-- After the target retraction the moving functor is `lower ; rigG`. -/
theorem GSig_retr (t : unitInterval) : (GSig d I hs t).comp (rhoF d I hs) = (lowU d I).comp (rigG d I) := by
  have hobj : ∀ c, ((GSig d I hs t).comp (rhoF d I hs)).obMap c = ((lowU d I).comp (rigG d I)).obMap c := fun c =>
    base_ext ((retrF_ob_snd (R := ∅) ((GSig d I hs t).obMap c)).trans
      ((GSig_ob_snd d I hs t c).trans (rigG_ob_plus d I ((lowU d I).obMap c)).symm))
  refine caf_ext (funext hobj) (funext fun f => Prod.ext ?_ ?_)
  · exact (ContArrowFunctor.src_morMap _ f).trans ((hobj _).trans (ContArrowFunctor.src_morMap _ f).symm)
  · change lab _ ((rhoF d I hs).morMap ((GSig d I hs t).morMap f)) = lab _ ((rigG d I).morMap ((lowU d I).morMap f))
    rw [retrF_lab, GSig_lab, rigU_lab_eq, rigG_lab_eq, cmpDH_lab_low]

set_option maxHeartbeats 4000000 in
/-- After the target retraction the conjugated family does not move. -/
theorem conj_retr_const (t : unitInterval) :
    (conjFun (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}) (GSig d I hs t) (aU d I hs hne)
      (continuous_aU d I hs hne)).comp (rhoF d I hs) =
    (conjFun (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}) (GSig d I hs 0) (aU d I hs hne)
      (continuous_aU d I hs hne)).comp (rhoF d I hs) := by
  have hobj : ∀ c, ((conjFun (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}) (GSig d I hs t) (aU d I hs hne)
      (continuous_aU d I hs hne)).comp (rhoF d I hs)).obMap c =
      ((conjFun (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}) (GSig d I hs 0) (aU d I hs hne)
        (continuous_aU d I hs hne)).comp (rhoF d I hs)).obMap c := fun c =>
    base_ext ((retrF_ob_snd (R := ∅) _).trans
      ((conj_ob_snd (GSig d I hs t) (aU d I hs hne) (continuous_aU d I hs hne) c).trans
      ((congrArg (· * ((aU d I hs hne c).2)⁻¹) ((GSig_ob_snd d I hs t c).trans (GSig_ob_snd d I hs 0 c).symm)).trans
        ((conj_ob_snd (GSig d I hs 0) (aU d I hs hne) (continuous_aU d I hs hne) c).symm.trans
          (retrF_ob_snd (R := ∅) _).symm))))
  refine caf_ext (funext hobj) (funext fun f => Prod.ext ?_ ?_)
  · exact (ContArrowFunctor.src_morMap _ f).trans ((hobj _).trans (ContArrowFunctor.src_morMap _ f).symm)
  · change lab _ ((rhoF d I hs).morMap ((conjFun (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}) (GSig d I hs t)
        (aU d I hs hne) (continuous_aU d I hs hne)).morMap f)) =
      lab _ ((rhoF d I hs).morMap ((conjFun (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}) (GSig d I hs 0)
        (aU d I hs hne) (continuous_aU d I hs hne)).morMap f))
    rw [retrF_lab, retrF_lab, conj_lab, conj_lab, GSig_lab, GSig_lab]

/-- After the target retraction the conjugated family is `lower ; mayG`. -/
theorem conjU_retr (t : unitInterval) :
    (conjFun (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}) (GSig d I hs t) (aU d I hs hne)
      (continuous_aU d I hs hne)).comp (rhoF d I hs) = (lowU d I).comp (mayG d I) := by
  rw [conj_retr_const, conjU_zero, mayU_retr]

set_option maxHeartbeats 4000000 in
/-- The `GL⁺` coordinate of `mayU` is that of `mayG` on the lowered object. -/
theorem mayU_plus (c : (actDR I (blockRS d s)).actionCat.Ob) :
    (show _ × GLPlus n (gamI (ptD d.toFun) (rJ I)) from (mayU d I hs hne).obMap c).2 =
      (show _ × GLPlus n (gamI (ptD d.toFun) (rJ I)) from (mayG d I).obMap ((lowU d I).obMap c)).2 := by
  have h := congrArg (fun F : ContArrowFunctor _ _ => (show _ × GLPlus n (gamI (ptD d.toFun) (rJ I)) from F.obMap c).2)
    (mayU_retr d I hs hne)
  exact (retrF_ob_snd (R := ∅) ((mayU d I hs hne).obMap c)).symm.trans h

end StableAdams.SectionedFibrationClassification.FracQ
