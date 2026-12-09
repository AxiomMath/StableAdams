module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.StructureMaps
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.ActionCategoryNaturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLHigherLabels
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.RigidRetraction
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The D-side comparison into `rigidGL` commutes with the rigid retractions

* **`obDH_yRetr`**: resetting the coordinates outside `R` on the realized `(D, GL)` locus corresponds, through `sphD`
  and `labPlusD`, to `rigidRetrX`;
* `oRetr`, `oRetr_act`, **`retrDR`**: the rigid retraction of the realized rigid action `actDR I S → actDR I R`;
  `retrGLF`: the rigid retraction functor on `rigidGL`;
* **`cmpDH_retr`**: `retrDR ⋙ cmpDHFun R = cmpDHFun S ⋙ retrGLF`, strictly, as continuous internal functors.

This is the first link of the chain moving the proved fibre type of the rigid `GL` bundle
(`RigidGLSphereBundle.isCubicalWeakEquivalence_rigidFiberComparison`) to the topological `GL(𝒟)` sections.
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
  StableAdams.ConnectiveComplexKTheory.Graded

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n : ℕ} (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S R : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n)

/-- **The D-side coordinate objects commute with the rigid retractions**: resetting the coordinates outside `R` on
the realized `(D, GL)` locus corresponds, through `sphD` and `labPlusD`, to `rigidRetrX` on `rigidGL`. -/
theorem obDH_yRetr (y : YSD I S) :
    obDH I R (yRetr n (gradeOf (vecI I)) PD (up (nz S.carrier)) (up (nz R.carrier)) y) =
      Prod.map (rigidRetrX (I := Iv I) (Sv S) (Sv R)) id (obDH I S y) := by
  refine Prod.ext (funext fun t => Subtype.ext ?_) rfl
  change sphD (Iv I t) (if (eSucc n t).1 ∈ (up (nz R.carrier)).carrier then _ else _) =
    (if decide (t ∈ Sv R) then _ else sphBase (Iv I t))
  have hiff : (eSucc n t).1 ∈ (up (nz R.carrier)).carrier ↔ t ∈ Sv R := by
    rw [mem_Sv]
    show t.succ ∈ (up (nz R.carrier)).carrier ↔ _
    rw [succ_mem_up]
    simp [nz]
  by_cases h1 : (eSucc n t).1 ∈ (up (nz R.carrier)).carrier
  · simp only [h1, hiff.1 h1, decide_true, ↓reduceIte]
    rfl
  · have h2 : t ∉ Sv R := fun h => h1 (hiff.2 h)
    simp only [h1, h2, decide_false, ↓reduceIte, Bool.false_eq_true]
    exact sphD_ptR _

/-- The rigid retraction on the realized `(D, GL)` locus, through the coordinates. -/
def oRetr (y : OIQS dglBlock dglGroupConds (vecI I) (up (nz S.carrier))) :
    OIQS dglBlock dglGroupConds (vecI I) (up (nz R.carrier)) :=
  (fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz R.carrier))).symm
    (yRetr n (gradeOf (vecI I)) PD (up (nz S.carrier)) (up (nz R.carrier))
      (fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz S.carrier)) y))

theorem continuous_oRetr : Continuous (oRetr I S R) :=
  (fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz R.carrier))).symm.continuous.comp
    ((continuous_yRetr _ _ _ _ _).comp (fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz S.carrier))).continuous)

theorem oRetr_act (y : OIQS dglBlock dglGroupConds (vecI I) (up (nz S.carrier))) (m : MPD I) :
    oRetr I S R ((actDR I S).act y m) = (actDR I R).act (oRetr I S R y) (MonoidHom.id _ m) := by
  apply (fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz R.carrier))).injective
  have h1 := fib_actS dglBlock dglGroupConds (vecI I)
    StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedDGL_pointedLabels (up (nz S.carrier)) y m
  have h2 := fib_actS dglBlock dglGroupConds (vecI I)
    StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedDGL_pointedLabels (up (nz R.carrier)) (oRetr I S R y) m
  have h3 : fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz R.carrier)) (oRetr I S R y) =
      yRetr n (gradeOf (vecI I)) PD (up (nz S.carrier)) (up (nz R.carrier))
        (fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz S.carrier)) y) :=
    Homeomorph.apply_symm_apply _ _
  refine (Homeomorph.apply_symm_apply _ _).trans ((congrArg _ h1).trans ?_)
  refine ((yRetr_equiv n (gradeOf (vecI I)) PD StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedDGL_pointedLabels
    (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whY_realizedDGL n _)
    (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whM_realizedDGL n _) _ _ _ m).trans ?_).trans h2.symm
  rw [h3]; rfl

/-- **The D-side rigid retraction functor.** -/
def retrDR : ContArrowFunctor (actDR I S).actionCat (actDR I R).actionCat :=
  actHomFunctorM (actDR I S) (actDR I R) (oRetr I S R) (continuous_oRetr I S R) (MonoidHom.id _) continuous_id
    (oRetr_act I S R)

/-- **The rigid retraction functor** on `rigidGL`. -/
def retrGLF : ContArrowFunctor (rigidGL n (Iv I) (Sv S)).actionCat (rigidGL n (Iv I) (Sv R)).actionCat :=
  actHomFunctorM (rigidGL n (Iv I) (Sv S)) (rigidGL n (Iv I) (Sv R)) (Prod.map (rigidRetrX (Sv S) (Sv R)) id)
    ((continuous_rigidRetrX _ _).prodMap continuous_id) (MonoidHom.id _) continuous_id
    (rigidRetrGL_equiv (Sv S) (Sv R))

theorem caf_ext {A B : ContArrowCat.{0}} {F G : ContArrowFunctor A B} (h1 : F.obMap = G.obMap)
    (h2 : F.morMap = G.morMap) : F = G := by
  cases F; cases G; cases h1; cases h2; rfl

theorem obDHR_oRetr (y : OIQS dglBlock dglGroupConds (vecI I) (up (nz S.carrier))) :
    obDHR I R (oRetr I S R y) = Prod.map (rigidRetrX (Sv S) (Sv R)) id (obDHR I S y) := by
  unfold obDHR oRetr
  rw [Homeomorph.apply_symm_apply]
  exact obDH_yRetr I S R _

/-- **The D-side comparison commutes with the rigid retractions.** -/
theorem cmpDH_retr : (retrDR I S R).comp (cmpDHFun I R) = (cmpDHFun I S).comp (retrGLF I S R) := by
  refine caf_ext (funext fun y => obDHR_oRetr I S R y) (funext fun q => ?_)
  exact Prod.ext (obDHR_oRetr I S R _) rfl

end StableAdams.ArithmeticFractureSquare.DiskSphere
