module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.CubeFamily.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.CollapsedFace
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The all-collapsed face of the GL-side cube family is `h_D` of the actual iterated tensor

* `cubeD_zero`: at the all-collapsed cube vertex `0` every denominator is the minimal block radius (`dU_zero`);
* **`cubeF_zero_gen`**: hence the all-collapsed face of the cube-parameter block family (`cubeF`) is `∞` if a
  block is at its tip and otherwise the common-minimum normalization `b ↦ μ⁻¹ • cvec (x b)`, `μ = min_b r_b`;
* `cubeF_zero_eq_blockF_zero`: it agrees with the collapsed face of the tree family for every rooted cluster data
  (cp DFace `blockF_zero_gen`);
* **`dXr_tensN_eq_cubeF`**: `h_D (X 0 ⊗ ⋯ ⊗ X n)` — `h_D` of the actual iterated realized `(𝒟, GL)` tensor — is the
  flattened all-collapsed face of the cube family at the blocks `xrMC (X b)`, on all points (cp DTensorN
  `dXr_tensN_eq_blockF`, with the trivial root tree).

This is the fusion relation of the GL-side face-fusion quotient at the top cluster: a string of blocks whose cube
parameter is fully collapsed has the same comparison value as the single block given by their actual `𝒟` tensor.
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

section gen

variable {n : ℕ} (d : Fin n → ℕ)

theorem cubeD_zero [NeZero n] (x : BStr d) (b : Fin n) :
    cubeD d (x, fun _ _ => 0) b = Finset.univ.inf' Finset.univ_nonempty fun j => (rad (x j) : ℝ) :=
  dU_zero (ContinuousMap.id I) (radV d x) b

/-- **The all-collapsed face of the cube family is the common-minimum normalization.** -/
theorem cubeF_zero_gen [NeZero n] (x : BStr d) :
    cubeF d (x, fun _ _ => 0) =
      if ∃ j, (rad (x j) : ℝ) = 0 then OnePoint.infty
      else ((fun b => ((((Finset.univ.inf' Finset.univ_nonempty fun j => (rad (x j) : ℝ)))⁻¹ : ℝ) : ℂ) • cvec (x b) :
        BVec d) : OnePoint (BVec d)) := by
  by_cases h : ∃ j, (rad (x j) : ℝ) = 0
  · simp only [h, ↓reduceIte]
    exact cubeF_tip d h _
  · simp only [h, ↓reduceIte]
    push Not at h
    rw [cubeF, genFD_of_pos d _ (q := (x, fun _ _ => 0)) h]
    congr 1
    funext b
    rw [cubeD_zero d x b]
    unfold cvec
    rw [smul_smul]
    congr 1
    push_cast
    ring

theorem cubeF_zero_eq_blockF_zero [NeZero n] (m : Fin n → ℕ) (C : (l : Fin n) → Fin (m l + 1) → Finset (Fin n))
    (hmem : ∀ l i, l ∈ C l i) (hroot : ∀ l, C l (Fin.last (m l)) = Finset.univ) (x : BStr d) :
    cubeF d (x, fun _ _ => 0) = blockF d m C hmem (x, fun _ _ => 0) := by
  rw [cubeF_zero_gen, blockF_zero_gen d m C hmem hroot]

end gen

/-- The trivial root-only cluster data. -/
abbrev rootC (n : ℕ) : (l : Fin n) → Fin ((fun _ => 0) l + 1) → Finset (Fin n) := fun _ _ => Finset.univ

/-- **`h_D` of the actual iterated tensor is the flattened all-collapsed face of the cube family.** -/
theorem dXr_tensN_eq_cubeF {n : ℕ} (d : Fin (n + 1) → ℕ) (X : ∀ b, dglBlock.Xr (d b + 1)) :
    dXr (gradeN n d) (tensN n d X) =
      OnePoint.map (flatN d) (cubeF (fun b => d b + 1)
        ((fun b => (xrMC (d b) (X b) : StableAdams.SimplicialSpaceRealization.MCone (iota (d b + 1)))), fun _ _ => 0)) := by
  exact (dXr_tensN_eq_blockF d (fun _ => 0) (rootC (n + 1)) (fun _ _ => Finset.mem_univ _) (fun _ => rfl) X).trans
    (congrArg (OnePoint.map (flatN d)) (cubeF_zero_eq_blockF_zero (fun b => d b + 1) (fun _ => 0) (rootC (n + 1))
      (fun _ _ => Finset.mem_univ _) (fun _ => rfl) _).symm)

end StableAdams.ArithmeticFractureSquare.Coherent
