module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.Naturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLHigherLabels
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.StructureMaps
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLRigidRetraction
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
  StableAdams.ConnectiveComplexKTheory.Graded

/-!
# The D-side comparison into `rigidGL` commutes with the rigid inclusions

* `Sv_mono`, `inclGLF`: rigid inclusion functor on `rigidGL`;
* `obDHR_incl`, **`cmpDH_incl`**: `realRaise ⋙ cmpDHFun S = cmpDHFun R ⋙ inclGLF`, strictly (the inclusion analogue of
  `cmpDH_retr`).
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n : ℕ} (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) {R S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n}

theorem Sv_mono (h : R.carrier ⊆ S.carrier) : Sv R ⊆ Sv S := fun t ht => by
  simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact h ht

/-- **rigid inclusion functor** on `rigidGL`. -/
def inclGLF (h : R.carrier ⊆ S.carrier) :
    ContArrowFunctor (rigidGL n (Iv I) (Sv R)).actionCat (rigidGL n (Iv I) (Sv S)).actionCat :=
  actHomFunctorM (rigidGL n (Iv I) (Sv R)) (rigidGL n (Iv I) (Sv S)) (Prod.map (rigidInclX (Sv_mono h)) id)
    ((continuous_rigidInclX _).prodMap continuous_id) (MonoidHom.id _) continuous_id (fun _ _ => rfl)

theorem obDHR_incl (h : R.carrier ⊆ S.carrier) (y : OIQS dglBlock dglGroupConds (vecI I) (up (nz R.carrier))) :
    obDHR I S (inclQS dglBlock dglGroupConds (vecI I) (nz_mono h) y) =
      Prod.map (rigidInclX (I := Iv I) (Sv_mono h)) id (obDHR I R y) := by
  refine Prod.ext (funext fun t => Subtype.ext ?_) rfl
  rfl

/-- **The D-side comparison commutes with the rigid inclusions.** -/
theorem cmpDH_incl (h : R.carrier ⊆ S.carrier) :
    (realRaise dglBlock dglGroupConds (vecI I) (fun _ _ => realizedDGL_vui _)
      StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedDGL_pointedLabels
      (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whY_realizedDGL n _)
      (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whM_realizedDGL n _) (nz_mono h)).comp (cmpDHFun I S) =
      (cmpDHFun I R).comp (inclGLF I h) :=
  caf_ext (funext (obDHR_incl I h)) (funext fun q => Prod.ext (obDHR_incl I h _) rfl)

end StableAdams.ArithmeticFractureSquare.DiskSphere
