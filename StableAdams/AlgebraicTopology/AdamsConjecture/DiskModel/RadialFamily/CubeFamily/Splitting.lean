module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.CubeFamily.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.Restriction
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict tensor law of the cube-parameter block family

For a block string on `Fin (a + b)` (blocks of dimensions `D`) and the block cube parameter `blockU s t` (cross
distance `1`):

* `radV_split`: the radius vector of the juxtaposition is the concatenation of the radius vectors of the halves;
* `cubeD_fuse_left`, `cubeD_fuse_right`: the cube denominators of the juxtaposition restrict to those of the halves
  (`dU_fuse_left/right`);
* **`cubeF_split`**: the cube-parameter block family (`cubeF`) of the juxtaposition is the **smash pair** of the
  families of the two halves, at every pair of cube parameters — the strict tensor law of the
  GL-side comparison map.
-/

open Topology Filter unitInterval StableAdams.SimplicialSpaceRealization

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable {a b : ℕ} (D : Fin (a + b) → ℕ)

theorem radV_split (x : BStr D) :
    radV D x = Fin.append (radV (D ∘ lft) (restrStr D lft x)) (radV (D ∘ rgt) (restrStr D rgt x)) := by
  funext j
  refine Fin.addCases (motive := fun j => radV D x j = Fin.append _ _ j) (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

theorem cubeD_fuse_left (x : BStr D) (s : Par a) (t : Par b) (i : Fin a) :
    cubeD D (x, blockU s t) (lft i) = cubeD (D ∘ lft) (restrStr D lft x, s) i := by
  unfold cubeD
  rw [radV_split D x]
  exact dU_fuse_left (ContinuousMap.id I) _ _ s t i

theorem cubeD_fuse_right (x : BStr D) (s : Par a) (t : Par b) (i : Fin b) :
    cubeD D (x, blockU s t) (rgt i) = cubeD (D ∘ rgt) (restrStr D rgt x, t) i := by
  unfold cubeD
  rw [radV_split D x]
  exact dU_fuse_right (ContinuousMap.id I) _ _ s t i

/-- **The strict tensor law**: the cube-parameter family of a juxtaposition is the smash pair of the families of its
halves. -/
theorem cubeF_split (x : BStr D) (s : Par a) (t : Par b) :
    OnePoint.map (restrPair D) (cubeF D (x, blockU s t)) =
      smashProd (cubeF (D ∘ lft) (restrStr D lft x, s)) (cubeF (D ∘ rgt) (restrStr D rgt x, t)) := by
  by_cases h : ∃ j, (rad (x j) : ℝ) = 0
  · obtain ⟨j, hj⟩ := h
    rw [cubeF_tip D ⟨j, hj⟩]
    refine Fin.addCases (motive := fun j => (rad (x j) : ℝ) = 0 → _) (fun i hi => ?_) (fun i hi => ?_) j hj
    · rw [cubeF_tip (D ∘ lft) (x := restrStr D lft x) ⟨i, hi⟩, smashProd_infty_left]
      rfl
    · rw [cubeF_tip (D ∘ rgt) (x := restrStr D rgt x) ⟨i, hi⟩, smashProd_infty_right]
      rfl
  · push Not at h
    have hl : ∀ i, (rad (restrStr D lft x i) : ℝ) ≠ 0 := fun i => h (lft i)
    have hr : ∀ i, (rad (restrStr D rgt x i) : ℝ) ≠ 0 := fun i => h (rgt i)
    rw [cubeF, genFD_of_pos D _ (q := (x, blockU s t)) h, cubeF, genFD_of_pos (D ∘ lft) _ (q := (_, s)) hl,
      cubeF, genFD_of_pos (D ∘ rgt) _ (q := (_, t)) hr, smashProd_coe]
    show (OnePoint.some _ : OnePoint (BVec (D ∘ lft) × BVec (D ∘ rgt))) = OnePoint.some _
    congr 1
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · show (((rad (x (lft i)) : ℝ) / cubeD D (x, blockU s t) (lft i) : ℝ) : ℂ) • finPt (coneSph (x (lft i))) =
        (((rad (x (lft i)) : ℝ) / cubeD (D ∘ lft) (restrStr D lft x, s) i : ℝ) : ℂ) • finPt (coneSph (x (lft i)))
      rw [cubeD_fuse_left]
    · show (((rad (x (rgt i)) : ℝ) / cubeD D (x, blockU s t) (rgt i) : ℝ) : ℂ) • finPt (coneSph (x (rgt i))) =
        (((rad (x (rgt i)) : ℝ) / cubeD (D ∘ rgt) (restrStr D rgt x, t) i : ℝ) : ℂ) • finPt (coneSph (x (rgt i)))
      rw [cubeD_fuse_right]

end StableAdams.ArithmeticFractureSquare.Coherent
