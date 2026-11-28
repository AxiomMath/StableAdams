module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.CubeFamily.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.CubeFamily.Fusion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fusion of the cube family along a coordinate reindexing, and the coordinates of the iterated concatenation

* `fuseVec ψ`: for a coordinate map `ψ : Σ_{j'} Fin (d' j') → Σ_j Fin (d j)` covering `φ` on block indices,
  the induced map `∏_j ℂ^{d j} → ∏_{j'} ℂ^{d' j'}`, `(fuseVec ψ v) j' k = v (ψ ⟨j', k⟩)`;
* **`cubeF_fuse_idx`**: the fusion relation of the cube family (`cubeF_fuse`) with `F = fuseVec ψ`, when the
  cone vectors of the fused string are the reindexed cone vectors (only needed off the tip);
* `concatIdx`, **`concatN_apply`**: the coordinates of the iterated concatenation (cp DTensorN `concatN`, the cone
  vector of the actual iterated `𝒟` tensor) are the block coordinates along `concatIdx`.
-/

open unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

section fuse

variable {n n' : ℕ} {d : Fin n → ℕ} {d' : Fin n' → ℕ} (s : Par n) (s' : Par n') (φ : Fin n → Fin n')

/-- The coordinate reindexing of block vectors. -/
def fuseVec (ψ : (Σ j' : Fin n', Fin (d' j')) → Σ j : Fin n, Fin (d j)) (v : BVec d) : BVec d' :=
  fun j' k => v (ψ ⟨j', k⟩).1 (ψ ⟨j', k⟩).2

/-- **Fusion of the cube family along a coordinate reindexing.** -/
theorem cubeF_fuse_idx (x : BStr d) (x' : BStr d') (hs' : ∀ j k, s' (φ j) (φ k) = s j k)
    (hsurj : Function.Surjective φ) (hle : ∀ j, (rad (x' (φ j)) : ℝ) ≤ rad (x j))
    (hmin : ∀ j, ∃ j₁, φ j₁ = φ j ∧ (rad (x' (φ j₁)) : ℝ) = rad (x j₁) ∧ (j₁ = j ∨ (s j₁ j : ℝ) = 0))
    (ψ : (Σ j' : Fin n', Fin (d' j')) → Σ j : Fin n, Fin (d j)) (hψ : ∀ p, φ (ψ p).1 = p.1)
    (hcv : (∀ j, (rad (x j) : ℝ) ≠ 0) → ∀ j' k, cvec (x' j') k = cvec (x (ψ ⟨j', k⟩).1) (ψ ⟨j', k⟩).2) :
    OnePoint.map (fuseVec ψ) (cubeF d (x, s)) = cubeF d' (x', s') := by
  by_cases h : ∃ j, (rad (x j) : ℝ) = 0
  · rw [cubeF_tip d h, cubeF_tip d' ((tip_iff_fuse s φ x x' hsurj hle hmin).1 h)]
    rfl
  · push Not at h
    refine cubeF_fuse s s' φ x x' hs' hsurj hle hmin (fuseVec ψ) (fun c v => ?_) ?_
    · funext j' k
      show c (φ (ψ ⟨j', k⟩).1) * v (ψ ⟨j', k⟩).1 (ψ ⟨j', k⟩).2 = c j' * v (ψ ⟨j', k⟩).1 (ψ ⟨j', k⟩).2
      rw [hψ]
    · funext j' k
      exact (hcv h j' k).symm

end fuse

/-- The coordinates of the iterated concatenation. -/
def concatIdx : (n : ℕ) → (d : Fin (n + 1) → ℕ) → Fin (gradeN n d + 1) → Σ b : Fin (n + 1), Fin (d b + 1)
  | 0, _, k => ⟨0, k⟩
  | n + 1, d, k => Fin.addCases (m := d 0 + 1) (n := gradeN n (Fin.tail d) + 1)
      (motive := fun _ => Σ b : Fin (n + 2), Fin (d b + 1))
      (fun i => ⟨0, i⟩) (fun i => ⟨(concatIdx n (Fin.tail d) i).1.succ, (concatIdx n (Fin.tail d) i).2⟩) k

theorem concatIdx_castAdd (n : ℕ) (d : Fin (n + 2) → ℕ) (i : Fin (d 0 + 1)) :
    concatIdx (n + 1) d (Fin.castAdd (gradeN n (Fin.tail d) + 1) i) = ⟨0, i⟩ :=
  Fin.addCases_left (motive := fun _ => Σ b : Fin (n + 2), Fin (d b + 1)) _

theorem concatIdx_natAdd (n : ℕ) (d : Fin (n + 2) → ℕ) (i : Fin (gradeN n (Fin.tail d) + 1)) :
    concatIdx (n + 1) d (Fin.natAdd (d 0 + 1) i) =
      ⟨(concatIdx n (Fin.tail d) i).1.succ, (concatIdx n (Fin.tail d) i).2⟩ :=
  Fin.addCases_right (motive := fun _ => Σ b : Fin (n + 2), Fin (d b + 1)) _

/-- **The coordinates of the iterated concatenation are block coordinates.** -/
theorem concatN_apply : ∀ (n : ℕ) (d : Fin (n + 1) → ℕ) (w : ∀ b, Fin (d b + 1) → ℂ) (k : Fin (gradeN n d + 1)),
    concatN n d w k = w (concatIdx n d k).1 (concatIdx n d k).2
  | 0, _, _, _ => rfl
  | n + 1, d, w, k => by
    refine Fin.addCases (m := d 0 + 1) (n := gradeN n (Fin.tail d) + 1)
      (motive := fun k : Fin (d 0 + 1 + (gradeN n (Fin.tail d) + 1)) =>
        concatN (n + 1) d w k = w (concatIdx (n + 1) d k).1 (concatIdx (n + 1) d k).2) (fun i => ?_) (fun i => ?_) k
    · show Fin.append (w 0) (concatN n (Fin.tail d) fun b : Fin (n + 1) => (w b.succ : Fin (Fin.tail d b + 1) → ℂ))
          (Fin.castAdd _ i) = _
      rw [Fin.append_left, concatIdx_castAdd]
    · show Fin.append (w 0) (concatN n (Fin.tail d) fun b : Fin (n + 1) => (w b.succ : Fin (Fin.tail d b + 1) → ℂ))
          (Fin.natAdd _ i) = _
      rw [Fin.append_right, concatIdx_natAdd]
      exact concatN_apply n (Fin.tail d) (fun b : Fin (n + 1) => (w b.succ : Fin (Fin.tail d b + 1) → ℂ)) i

end StableAdams.ArithmeticFractureSquare.Coherent
