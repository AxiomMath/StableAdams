module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.CubeFamily.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.MinRadiusNormalization
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.ClusterFusion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fusion of a collapsed cluster in the GL-side cube family

For block strings `x : BStr d` on `Fin n` and `x' : BStr d'` on `Fin n'`, an index map `φ` with the fusion hypotheses
of `cubeD_fuse`, and an identification `F : ∏_j ℂ^{d j} → ∏_{j'} ℂ^{d' j'}` which is
compatible with blockwise scalars along `φ` and sends the cone vectors of `x` to those of `x'`:

* `cubeF_comp_eq`: each coordinate of the cube family is the cone vector scaled by the inverse denominator,
  `(r / δ) • coneSph = δ⁻¹ • cvec`;
* `tip_iff_fuse`: a block of `x` is at its tip iff a block of `x'` is;
* **`cubeF_fuse`**: `F (cubeF (x, s)) = cubeF (x', s')` — the fusion relation of the GL-side cube family on an
  arbitrary collapsed cluster (instantiated at the top cluster with `F` the flattening of the actual iterated
  `𝒟` tensor).
-/

open unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n n' : ℕ} {d : Fin n → ℕ} {d' : Fin n' → ℕ} (s : Par n) (s' : Par n') (φ : Fin n → Fin n')

theorem cubeF_comp_eq (x : BStr d) (b : Fin n) (δ : ℝ) :
    ((((rad (x b) : ℝ) / δ : ℝ) : ℂ) • finPt (coneSph (x b)) : V (d b)) = (((δ⁻¹ : ℝ) : ℂ)) • cvec (x b) := by
  unfold cvec
  rw [smul_smul]
  congr 1
  push_cast
  ring

theorem tip_iff_fuse (x : BStr d) (x' : BStr d') (hsurj : Function.Surjective φ)
    (hle : ∀ j, (rad (x' (φ j)) : ℝ) ≤ rad (x j))
    (hmin : ∀ j, ∃ j₁, φ j₁ = φ j ∧ (rad (x' (φ j₁)) : ℝ) = rad (x j₁) ∧ (j₁ = j ∨ (s j₁ j : ℝ) = 0)) :
    (∃ j, (rad (x j) : ℝ) = 0) ↔ ∃ j', (rad (x' j') : ℝ) = 0 := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨φ j, le_antisymm (hj ▸ hle j) (rad (x' (φ j))).2.1⟩
  · rintro ⟨j', hj'⟩
    obtain ⟨j, rfl⟩ := hsurj j'
    obtain ⟨j₁, h1, h2, -⟩ := hmin j
    exact ⟨j₁, by rw [← h2, h1, hj']⟩

/-- **The fusion relation of the cube family.** -/
theorem cubeF_fuse (x : BStr d) (x' : BStr d') (hs' : ∀ j k, s' (φ j) (φ k) = s j k)
    (hsurj : Function.Surjective φ) (hle : ∀ j, (rad (x' (φ j)) : ℝ) ≤ rad (x j))
    (hmin : ∀ j, ∃ j₁, φ j₁ = φ j ∧ (rad (x' (φ j₁)) : ℝ) = rad (x j₁) ∧ (j₁ = j ∨ (s j₁ j : ℝ) = 0))
    (F : BVec d → BVec d') (hF : ∀ (c : Fin n' → ℂ) (v : BVec d), F (fun j => c (φ j) • v j) = fun j' => c j' • F v j')
    (hFv : F (fun j => cvec (x j)) = fun j' => cvec (x' j')) :
    OnePoint.map F (cubeF d (x, s)) = cubeF d' (x', s') := by
  by_cases h : ∃ j, (rad (x j) : ℝ) = 0
  · rw [cubeF_tip d h, cubeF_tip d' ((tip_iff_fuse s φ x x' hsurj hle hmin).1 h)]
    rfl
  · have h' : ∀ j', (rad (x' j') : ℝ) ≠ 0 := fun j' hj' => h ((tip_iff_fuse s φ x x' hsurj hle hmin).2 ⟨j', hj'⟩)
    push Not at h
    rw [cubeF, genFD_of_pos d _ (q := (x, s)) h, cubeF, genFD_of_pos d' _ (q := (x', s')) h']
    show (OnePoint.some _ : OnePoint (BVec d')) = OnePoint.some _
    congr 1
    have e1 : (fun b => ((((rad (x b) : ℝ) / cubeD d (x, s) b : ℝ) : ℂ) • finPt (coneSph (x b)) : V (d b))) =
        fun b => (fun j' => (((cubeD d' (x', s') j')⁻¹ : ℝ) : ℂ)) (φ b) • cvec (x b) := by
      funext b
      rw [cubeF_comp_eq, cubeD_fuse s φ s' x x' hs' hsurj hle hmin b]
    have e2 : (fun b => ((((rad (x' b) : ℝ) / cubeD d' (x', s') b : ℝ) : ℂ) • finPt (coneSph (x' b)) : V (d' b))) =
        fun b => (((cubeD d' (x', s') b)⁻¹ : ℝ) : ℂ) • cvec (x' b) := by
      funext b
      rw [cubeF_comp_eq]
    erw [e1, e2]
    rw [hF (fun j' => (((cubeD d' (x', s') j')⁻¹ : ℝ) : ℂ)) (fun j => cvec (x j)), hFv]

end StableAdams.ArithmeticFractureSquare.Coherent
