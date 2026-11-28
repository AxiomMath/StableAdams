module

public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.LeftHornLifting
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The top value of a fibre simplex of the relative nerve

For `Y : B ⥤ SSet` and a simplex `x` of `Y(c)`, the top value of the simplex `fiberSimp Y c x` of
the relative nerve `R_B Y`, which lies over the constant chain at `c`, is `x` (`topv_fiberSimp'`).
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve

variable {B : Type u} [SmallCategory B] {Y : B ⥤ SSet.{u}}

/-! ### Top values -/

lemma topv_fiberSimp' {c : B} {q : ℕ} (x : (Y.obj c).obj (op ⦋q⦌)) : topv (fiberSimp Y c x) = x := by
  change (Y.map (𝟙 c)).app _ ((SSet.yonedaEquiv.symm x).app _ (stdSimplex.objEquiv.symm (𝟙 _))) = x
  rw [Y.map_id]
  exact (yonedaEquiv_symm_app_objEquiv_symm x (𝟙 _)).trans (by rw [op_id, CategoryTheory.Functor.map_id]; rfl)

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
