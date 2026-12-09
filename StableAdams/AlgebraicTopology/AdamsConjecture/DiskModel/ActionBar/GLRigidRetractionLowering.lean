module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLRigidRetraction
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.NaturalityLowering
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
  StableAdams.ConnectiveComplexKTheory.Graded

/-!
# The D-side rigid retraction is realized lowering

* **`oRetr_eq_lowerQS`**: the coordinate retraction `oRetr` of the realized `(𝒟, GL)` rigid locus (reset the
  coordinates outside `R`) is realized lowering `y ↦ ins_R (retr_R y)` (`lowerQS`);
* **`retrDR_eq_realLower`**: hence the D-side rigid retraction functor `retrDR` is `realLower`.

Together with `cmpDH_retr` this identifies the retraction square of the realized May model with that of
`rigidGL`.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n : ℕ} (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S R : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n)

/-- **The coordinate retraction is realized lowering** `y ↦ ins_R (retr_R y)`. -/
theorem oRetr_eq_lowerQS (y : OIQS dglBlock dglGroupConds (vecI I) (up (nz S.carrier))) :
    oRetr I S R y = lowerQS dglBlock dglGroupConds (vecI I) (nz R.carrier) y := by
  apply (fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz R.carrier))).injective
  rw [oRetr, Homeomorph.apply_symm_apply]
  apply Subtype.ext
  apply oIFiber_ext dglBlock dglGroupConds (vecI I)
  · intro t
    change (if t.1 ∈ (up (nz R.carrier)).carrier then _ else _) = _
    split_ifs with ht
    · exact ((oIFiber_insQ_retrQ dglBlock dglGroupConds (vecI I) (nz R.carrier)
        (show OIS0 dglBlock dglGroupConds (vecI I) (up (nz S.carrier)) from y).1).2 t ht).symm
    · exact (insQ_rigid dglBlock dglGroupConds (vecI I) (nz R.carrier) _ t ht).symm
  · exact (oIFiber_insQ_retrQ dglBlock dglGroupConds (vecI I) (nz R.carrier)
        (show OIS0 dglBlock dglGroupConds (vecI I) (up (nz S.carrier)) from y).1).1.symm

/-- **The D-side rigid retraction functor is realized lowering functor.** -/
theorem retrDR_eq_realLower :
    retrDR I S R = realLower dglBlock dglGroupConds (vecI I) (fun _ _ => realizedDGL_vui _)
      StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedDGL_pointedLabels
      (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whY_realizedDGL n _)
      (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whM_realizedDGL n _) (nz R.carrier) (nz S.carrier) :=
  caf_ext (funext (oRetr_eq_lowerQS I S R)) (funext fun q => Prod.ext (oRetr_eq_lowerQS I S R _) rfl)

end StableAdams.ArithmeticFractureSquare.DiskSphere
