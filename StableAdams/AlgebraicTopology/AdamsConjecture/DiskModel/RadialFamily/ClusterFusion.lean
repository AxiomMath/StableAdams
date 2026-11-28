module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.CubeFamily.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fusion of a collapsed cluster in the coherent denominators

For radii `ρ : Fin n → I` and a cube parameter `s`, and an index map `φ : Fin n → Fin n'` with fused radii `ρ'` and
fused parameter `s'` (`s' (φ j) (φ k) = s j k`):

* **`dU_fuse`**: if `φ` is surjective, the fused radii never exceed the original ones, and every class of `φ` has a
  representative `j₁` realizing the fused radius with `s j₁ j = 0` (or `j₁ = j`), then every coherent denominator is
  preserved: `dU (ρ, s) k = dU (ρ', s') (φ k)`;
* `cubeD_fuse`: the same for the cube denominators on block strings.

This is the denominator half of the fusion relation of the GL-side face-fusion quotient on an arbitrary collapsed
cluster.
-/

open unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n n' : ℕ} (ρ : Fin n → I) (s : Par n) (φ : Fin n → Fin n') (ρ' : Fin n' → I) (s' : Par n')

/-- **Fusion preserves the coherent denominators.** -/
theorem dU_fuse (hs' : ∀ j k, s' (φ j) (φ k) = s j k) (hsurj : Function.Surjective φ)
    (hle : ∀ j, (ρ' (φ j) : ℝ) ≤ ρ j)
    (hmin : ∀ j, ∃ j₁, φ j₁ = φ j ∧ (ρ' (φ j₁) : ℝ) = ρ j₁ ∧ (j₁ = j ∨ (s j₁ j : ℝ) = 0)) (k : Fin n) :
    dU (ContinuousMap.id I) (ρ, s) k = dU (ContinuousMap.id I) (ρ', s') (φ k) := by
  unfold dU
  simp only [ContinuousMap.id_apply]
  apply le_antisymm
  · refine le_min ?_ (Finset.le_inf' _ _ fun j' _ => ?_)
    · obtain ⟨k₁, hk, hρk, hk₁⟩ := hmin k
      rw [← hk, hρk]
      rcases hk₁ with rfl | h0
      · exact min_le_left _ _
      · refine (min_le_right _ _).trans ((Finset.inf'_le _ (Finset.mem_univ k₁)).trans ?_)
        rw [h0]
        exact max_le le_rfl (ρ k₁).2.1
    · obtain ⟨j, rfl⟩ := hsurj j'
      obtain ⟨j₁, hj, hρj, -⟩ := hmin j
      rw [← hj, hρj, hs']
      exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j₁))
  · refine le_min ((min_le_left _ _).trans (hle k)) (Finset.le_inf' _ _ fun j _ => ?_)
    refine (min_le_right _ _).trans ((Finset.inf'_le _ (Finset.mem_univ (φ j))).trans ?_)
    rw [hs']
    exact max_le_max (hle j) le_rfl

variable {d : Fin n → ℕ} {d' : Fin n' → ℕ}

/-- **Fusion preserves the cube denominators on block strings.** -/
theorem cubeD_fuse (x : BStr d) (x' : BStr d') (hs' : ∀ j k, s' (φ j) (φ k) = s j k)
    (hsurj : Function.Surjective φ) (hle : ∀ j, (rad (x' (φ j)) : ℝ) ≤ rad (x j))
    (hmin : ∀ j, ∃ j₁, φ j₁ = φ j ∧ (rad (x' (φ j₁)) : ℝ) = rad (x j₁) ∧ (j₁ = j ∨ (s j₁ j : ℝ) = 0)) (k : Fin n) :
    cubeD d (x, s) k = cubeD d' (x', s') (φ k) :=
  dU_fuse (radV d x) s φ (radV d' x') s' hs' hsurj hle hmin k

end StableAdams.ArithmeticFractureSquare.Coherent
