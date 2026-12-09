module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LevelTransport.ShiftedUnitary
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuity of the level transport

* **`continuous_of_index`** (generic): a function is continuous if it is continuous on every fibre of a continuous map
  to a discrete space;
* **`continuous_shiftV`**: for every target level `k`, the transported matrix `f ↦ shiftV f k` is a continuous function
  of the telescope arrow `f` (subspace `{f // β = idV n}` of the arrow space of `S⁻¹𝒰`, into matrices with the product
  topology). On each fibre of the locally constant shape `(m, n, M, N)` it is an explicit block expression in the
  entries of `α` and `φ`.

This is the continuity input for the internal transport functor.
-/

noncomputable section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

/-- **Continuity on the fibres of a locally constant index.** -/
theorem continuous_of_index {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]
    [DiscreteTopology D] (g : X → D) (hg : Continuous g) (F : X → Y) (hloc : ∀ d, ContinuousOn F {x | g x = d}) :
    Continuous F :=
  continuous_iff_continuousAt.2 fun x =>
    (hloc (g x)).continuousAt (IsOpen.mem_nhds (hg.isOpen_preimage {g x} (isOpen_discrete _)) rfl)

/-- Telescope arrows. -/
abbrev TelArrSub : Type := {f : SMor // f.β = idV f.n}

/-- The shape `(m, n, M, N)` of an arrow. -/
def shapeOf (f : TelArrSub) : ℕ × ℕ × ℕ × ℕ := (f.1.m, f.1.n, f.1.M, f.1.N)

theorem continuous_shapeOf : Continuous shapeOf :=
  ((cont_m.prodMk (cont_n.prodMk (cont_M.prodMk cont_N)))).comp continuous_subtype_val

/-- The block expression of `shiftV` for a fixed shape. -/
def shiftExpr (k i j : ℕ) (d : ℕ × ℕ × ℕ × ℕ) (f : TelArrSub) : ℂ :=
  if i < d.2.2.1 then (if j < d.2.2.1 then (if j < d.1 then f.1.α i j else f.1.φ i (j - d.1 + d.2.1)) else 0)
  else (if j < d.2.2.1 then 0 else idV (k - d.2.2.2) (i - d.2.2.1) (j - d.2.2.1))

theorem continuous_shiftExpr (k i j : ℕ) (d : ℕ × ℕ × ℕ × ℕ) : Continuous (shiftExpr k i j d) := by
  unfold shiftExpr
  refine continuous_if_const _ (fun _ => continuous_if_const _ (fun _ => continuous_if_const _ (fun _ => ?_)
    (fun _ => ?_)) (fun _ => continuous_const)) (fun _ => continuous_const)
  · exact (continuous_apply j).comp ((continuous_apply i).comp (cont_α.comp continuous_subtype_val))
  · exact (continuous_apply _).comp ((continuous_apply i).comp (cont_φ.comp continuous_subtype_val))

theorem shiftV_eq_expr (k i j : ℕ) (f : TelArrSub) : shiftV f.1 k i j = shiftExpr k i j (shapeOf f) f := rfl

/-- **The level transport is continuous in the arrow.** -/
theorem continuous_shiftV (k : ℕ) : Continuous fun f : TelArrSub => shiftV f.1 k := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine continuous_of_index shapeOf continuous_shapeOf _ fun d => ?_
  refine (continuous_shiftExpr k i j d).continuousOn.congr fun f hf => ?_
  change shiftV f.1 k i j = shiftExpr k i j d f
  rw [shiftV_eq_expr]
  have hf' : shapeOf f = d := hf
  rw [hf']

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
