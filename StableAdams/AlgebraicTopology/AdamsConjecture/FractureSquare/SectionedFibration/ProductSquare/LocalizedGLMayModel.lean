module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ProductSquare.Localization
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.ComparisonZigzag
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ProductSquare.TopologicalGLRetraction
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.ProjectionUniverseLift
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.Lowering
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.HomotopyCartesianInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.ArithmeticFractureSquare.FdCoord
open StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
open StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.ModP
attribute [local irreducible] ContArrowCat.internalNerve TopCat.toSSet


/-!
# Clause (2) of `componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization 𝟭))` and the realized May model, through literal `𝒫_p`

* `mayProj_lower`: the realized Segal projection `mayProjU` commutes with the realized lowering;
* **`isOrdHC_PU_glDiskRigidSections_iff_may`**: for a positive grade and positive pushed grades, the literal `𝒫_p` square of the
  clause (2) data of the actual `glDiskRigidSections (singularAnalyticRealization 𝟭)` (as in `clause2HC_componentwisePLocalization_iff`) is homotopy cartesian iff the literal
  `𝒫_p` square of the realized May model is: `isOrdHC_PU_iff_of_weq` along `SR glMayToGU` (weak, `weq_glMayToGU`)
  with the faces `glMayGUR_rretr`, `glMayGUR_tgtRetr`, `glMayGU_proj_sq`.
-/

noncomputable section
namespace StableAdams.ArithmeticFractureSquare.FdCoord

variable (p : ℕ) [Fact p.Prime] {n : ℕ} (I : Vec n) (U : RS n) {k : ℕ} (s : Fin k → Fin n)

theorem mayProj_lower (t : Fin n) :
    mayProjU I U t ≫ mayLowerU (MonoidGamma.push (FinPt.proj n t) I) (imageRS (FinPt.proj n t) I U)
        (imageRS (FinPt.proj n t) I (zeroRS n)) = mayLowerU I U (zeroRS n) ≫ mayProjU I (zeroRS n) t := by
  rw [mayProjU_eq, mayProjU_eq]
  refine ((Functor.map_comp _ _ _).symm.trans ?_).trans (Functor.map_comp _ _ _)
  exact congrArg _ (projMay_lower I U t).symm

theorem mayProj_lower_SR (r : Fin k) :
    SR.map (mayProjU I U (s r)) ≫ SR.map (mayLowerU (MonoidGamma.push (FinPt.proj n (s r)) I)
        (imageRS (FinPt.proj n (s r)) I U) (imageRS (FinPt.proj n (s r)) I (zeroRS n))) =
      SR.map (mayLowerU I U (zeroRS n)) ≫ SR.map (mayProjU I (zeroRS n) (s r)) := by
  rw [← SR.map_comp, ← SR.map_comp, mayProj_lower]

/-- **The literal `𝒫_p` clause (2) square of `glDiskRigidSections (singularAnalyticRealization 𝟭)` is that of the realized May model.** -/
theorem isOrdHC_PU_glDiskRigidSections_iff_may (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))
    (hc' : ∀ r, ¬ MonoidGamma.push (FinPt.proj n (s r)) I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)) :
    StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian
        (PUMap p (SR.map (mayLowerU I U (zeroRS n)))).hom
        (StableAdams.ArithmeticFractureSquare.Serre.piMap fun r => (PUMap p (SR.map (mayLowerU (MonoidGamma.push (FinPt.proj n (s r)) I)
          (imageRS (FinPt.proj n (s r)) I U) (imageRS (FinPt.proj n (s r)) I (zeroRS n))))).hom)
        (ContinuousMap.pi fun r => (PUMap p (SR.map (mayProjU I U (s r)))).hom)
        (ContinuousMap.pi fun r => (PUMap p (SR.map (mayProjU I (zeroRS n) (s r)))).hom)
        (StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.pair_square _ _ (PUMap_hsq p _ _ _ _ (mayProj_lower_SR I U s))) ↔
      StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian
        (PUMap p (SR.map (rretr (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X I U))).hom
        (StableAdams.ArithmeticFractureSquare.Serre.piMap fun r =>
          (PUMap p (SR.map (tgtRetr (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X (FinPt.proj n (s r)) I U))).hom)
        (ContinuousMap.pi fun r =>
          (PUMap p (SR.map ((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.lift (FinPt.proj n (s r)) I U))).hom)
        (ContinuousMap.pi fun r =>
          (PUMap p (SR.map ((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.lift (FinPt.proj n (s r)) I (zeroRS n)))).hom)
        (StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.pair_square _ _
          (PUMap_hsq p _ _ _ _ (lift_tgtRetr_SR (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT) I U fun r => FinPt.proj n (s r)))) := by
  have key := isOrdHC_PU_iff_of_weq p
    (SR.map (mayLowerU I U (zeroRS n)))
    (fun r => SR.map (mayLowerU (MonoidGamma.push (FinPt.proj n (s r)) I)
      (imageRS (FinPt.proj n (s r)) I U) (imageRS (FinPt.proj n (s r)) I (zeroRS n))))
    (fun r => SR.map (mayProjU I U (s r))) (fun r => SR.map (mayProjU I (zeroRS n) (s r))) (mayProj_lower_SR I U s)
    (SR.map (rretr (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X I U))
    (fun r => SR.map (tgtRetr (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X (FinPt.proj n (s r)) I U))
    (fun r => SR.map ((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.lift (FinPt.proj n (s r)) I U))
    (fun r => SR.map ((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.lift (FinPt.proj n (s r)) I (zeroRS n)))
    (lift_tgtRetr_SR (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT) I U fun r => FinPt.proj n (s r))
    (SR.map (glMayToGUR I U eT hc)) (SR.map (glMayToGUR I (zeroRS n) eT hc))
    (fun r => SR.map (glMayToGUR (MonoidGamma.push (FinPt.proj n (s r)) I) (imageRS (FinPt.proj n (s r)) I U) eT (hc' r)))
    (fun r => SR.map (glMayToGUR (MonoidGamma.push (FinPt.proj n (s r)) I)
      (imageRS (FinPt.proj n (s r)) I (zeroRS n)) eT (hc' r)))
    (by rw [← SR.map_comp, ← SR.map_comp, glMayGUR_rretr])
    (fun r => by rw [← SR.map_comp, ← SR.map_comp, glMayGUR_tgtRetr])
    (fun r => by rw [← SR.map_comp, ← SR.map_comp]; exact congrArg SR.map (glMayGU_proj_sq I U (s r) eT hc (hc' r)))
    (fun r => by
      rw [← SR.map_comp, ← SR.map_comp]; exact congrArg SR.map (glMayGU_proj_sq I (zeroRS n) (s r) eT hc (hc' r)))
    (weq_SR_map _ (weq_glMayToGU _ hc)) (weq_SR_map _ (weq_glMayToGU _ hc))
    (fun r => weq_SR_map _ (weq_glMayToGU _ (hc' r))) (fun r => weq_SR_map _ (weq_glMayToGU _ (hc' r)))
  exact key

end StableAdams.ArithmeticFractureSquare.FdCoord
