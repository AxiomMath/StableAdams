module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.CubeFamily.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The symmetry law of the cube-parameter block family

For a relabelling `e` of the blocks (block dimensions `d ∘ e`, block string `x ∘ e`, cube parameter `permPar e s`):

* `radV_perm`: the radius vector is permuted;
* `cubeD_perm`: the cube denominators are permuted (`dU_perm`);
* **`cubeF_perm`**: the cube-parameter block family (`cubeF`) permutes its block coordinates — the symmetry
  identity of the GL-side comparison map, at every cube parameter.
-/

open Topology Filter unitInterval StableAdams.SimplicialSpaceRealization

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n : ℕ} (d : Fin n → ℕ) (e : Equiv.Perm (Fin n))

theorem radV_perm (x : BStr d) : radV (d ∘ e) (fun b => x (e b)) = radV d x ∘ e := rfl

theorem cubeD_perm (x : BStr d) (s : Par n) (k : Fin n) :
    cubeD (d ∘ e) (fun b => x (e b), permPar e s) k = cubeD d (x, s) (e k) := by
  unfold cubeD
  rw [radV_perm]
  exact dU_perm (ContinuousMap.id I) e (radV d x) s k

/-- **The symmetry law**: relabelling the blocks permutes the coordinates of the family. -/
theorem cubeF_perm (x : BStr d) (s : Par n) :
    cubeF (d ∘ e) (fun b => x (e b), permPar e s) =
      OnePoint.map (fun w : BVec d => (fun b => w (e b) : BVec (d ∘ e))) (cubeF d (x, s)) := by
  by_cases h : ∃ j, (rad (x j) : ℝ) = 0
  · obtain ⟨j, hj⟩ := h
    rw [cubeF_tip d ⟨j, hj⟩ s,
      cubeF_tip (d ∘ e) (x := fun b => x (e b)) ⟨e.symm j, by show (rad (x (e (e.symm j))) : ℝ) = 0; rw [Equiv.apply_symm_apply]; exact hj⟩]
    rfl
  · push Not at h
    have h' : ∀ j, (rad ((fun b => x (e b)) j) : ℝ) ≠ 0 := fun j => h (e j)
    rw [cubeF, genFD_of_pos (d ∘ e) _ (q := (fun b => x (e b), permPar e s)) h', cubeF,
      genFD_of_pos d _ (q := (x, s)) h]
    show (OnePoint.some _ : OnePoint (BVec (d ∘ e))) = OnePoint.some _
    congr 1
    funext b
    show (((rad (x (e b)) : ℝ) / cubeD (d ∘ e) (fun b => x (e b), permPar e s) b : ℝ) : ℂ) •
        finPt (coneSph (x (e b))) =
      (((rad (x (e b)) : ℝ) / cubeD d (x, s) (e b) : ℝ) : ℂ) • finPt (coneSph (x (e b)))
    rw [cubeD_perm]

end StableAdams.ArithmeticFractureSquare.Coherent
