module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.FreeLoopHomotopy
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.HomotopyInvariance
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Conjugation along a path with different endpoints

The initial-segment square generalizes the loop-only construction in
`StableAdams.ArithmeticFractureSquare.Serre` to a path between arbitrary vertices, with inverse traversal first.
-/

open CategoryTheory Topology Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass StableAdams.ArithmeticFractureSquare.Serre
open scoped unitInterval Topology.Homotopy
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.PathConjugationSquare

variable {X : Type u} [TopologicalSpace X] {x y : X} (w : Path x y) (p : Path x x)

/-- The actual initial segment of a path, including its moving endpoint. -/
def initialSegment (t : unitInterval) : Path x (w t) where
  toFun s := w ⟨(s : ℝ) * t, unitInterval.mul_mem s.2 t.2⟩
  continuous_toFun := w.continuous.comp
    ((continuous_subtype_val.mul continuous_const).subtype_mk _)
  source' := (congrArg w (Subtype.ext (by simp))).trans w.source
  target' := congrArg w (Subtype.ext (one_mul _))

@[simp] theorem initialSegment_zero (s : unitInterval) : initialSegment w 0 s = x :=
  (congrArg w (Subtype.ext (by simp))).trans w.source

@[simp] theorem initialSegment_one (s : unitInterval) : initialSegment w 1 s = w s :=
  congrArg w (Subtype.ext (mul_one _))

/-- Joint continuity includes both initial-segment time and path time. -/
theorem continuous_initialSegment :
    Continuous fun t : unitInterval × unitInterval => initialSegment w t.1 t.2 :=
  w.continuous.comp (((continuous_subtype_val.comp continuous_snd).mul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _)

/-- The inverse initial segment is traversed before the original loop. -/
def conjugationFamily (t : unitInterval) : Path (w t) (w t) :=
  (((initialSegment w t).symm).trans p).trans (initialSegment w t)

/-- The full family is jointly continuous, not merely continuous on each time slice. -/
theorem continuous_conjugationFamily :
    Continuous fun t : unitInterval × unitInterval => conjugationFamily w p t.1 t.2 :=
  Path.trans_continuous_family
    (fun t => ((initialSegment w t).symm).trans p)
    (Path.trans_continuous_family (fun t => (initialSegment w t).symm)
      (Path.symm_continuous_family _ (continuous_initialSegment w))
      (fun _ : unitInterval => p) (p.continuous.comp continuous_snd))
    (initialSegment w) (continuous_initialSegment w)

/-- The ordinary-product square of conjugated loops at the moving vertex. -/
def conjugationSquare : C(unitInterval × unitInterval, X) :=
  ⟨fun t => conjugationFamily w p t.1 t.2, continuous_conjugationFamily w p⟩

/-- At zero time only constant endpoint segments flank the original loop. -/
theorem conjugationSquare_zero (t : unitInterval) :
    conjugationSquare w p (0, t) =
      (((Path.refl x).symm.trans p).trans (Path.refl x)) t := by
  apply path_trans_apply_congr _ _ _ _
  · intro s
    apply path_trans_apply_congr _ _ _ _
    · intro v
      change initialSegment w 0 (unitInterval.symm v) = x
      exact initialSegment_zero w _
    · exact fun _ => rfl
  · intro s
    exact initialSegment_zero w s

/-- At one time the full original path is traversed inversely and then forwards. -/
theorem conjugationSquare_one (t : unitInterval) :
    conjugationSquare w p (1, t) = ((w.symm.trans p).trans w) t := by
  apply path_trans_apply_congr _ _ _ _
  · intro s
    apply path_trans_apply_congr _ _ _ _
    · intro v
      change initialSegment w 1 (unitInterval.symm v) = w (unitInterval.symm v)
      exact initialSegment_one w _
    · exact fun _ => rfl
  · exact initialSegment_one w

/-- Both loop endpoints follow the actual vertex path throughout the square. -/
theorem conjugationSquare_endpoints (t : unitInterval) :
    conjugationSquare w p (t, 0) = w t ∧ conjugationSquare w p (t, 1) = w t :=
  ⟨(conjugationFamily w p t).source, (conjugationFamily w p t).target⟩

/-- Conjugation preserves the original ordered stable trace even across displayed basepoints. -/
theorem stableTrace_conjugation (E : Spectrum.{u})
    {x y : |toSSet.obj (E.E 0)|} (w : Path x y) (p : Path x x) :
    stableTrace E ((w.symm.trans p).trans w) = stableTrace E p := by
  have h := StableTraceFreeLoop.stableTrace_square E w
    (((Path.refl x).symm.trans p).trans (Path.refl x)) ((w.symm.trans p).trans w)
    (conjugationSquare w p) (conjugationSquare_zero w p)
    (conjugationSquare_one w p) (conjugationSquare_endpoints w p)
  apply h.symm.trans
  apply StableTracePathHomotopy.stableTrace_homotopic
  exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans p)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.PathConjugationSquare
