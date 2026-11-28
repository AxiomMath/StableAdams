module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.Equivariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cube-parameter family on strings of disk blocks (GL side)

The **cube** `Par n` of cluster radii carries the denominator `dU`; the GL-side block family
`blockF` uses tree parameters. This file puts the cube parameter on strings of higher-dimensional
disk blocks:

* `radV x = (rad (x b))_b` and **`cubeD`**: the coherent denominator `dU` evaluated on the vector of block radii;
* **`cubeF = genFD cubeD`**: `b ↦ (r_b / d_b) • coneSph (x b)` — the cube-parameter block family;
  **`continuous_cubeF`** (`continuous_genFD`);
* `cubeF_tip`: a tip block sends the family to `∞` (basepoint);
* **`cubeF_lin`**: blockwise linear equivariance (`coneLin`, in particular every `GL_{d_b}` and the compact unitary
  blocks), at every cube parameter.
-/

open Topology Filter unitInterval StableAdams.SimplicialSpaceRealization

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n : ℕ} (d : Fin n → ℕ)

/-- The vector of block radii. -/
def radV (x : BStr d) : Fin n → I := fun b => rad (x b)

theorem continuous_radV : Continuous fun q : BStr d × Par n => radV d q.1 :=
  continuous_pi fun b => rad.continuous.comp ((continuous_apply b).comp continuous_fst)

/-- **The cube-parameter denominators on block strings.** -/
def cubeD (q : BStr d × Par n) (b : Fin n) : ℝ := dU (ContinuousMap.id I) (radV d q.1, q.2) b

/-- **The cube-parameter block family.** -/
def cubeF : BStr d × Par n → OnePoint (BVec d) := genFD d (cubeD d)

theorem continuous_cubeD (b : Fin n) : Continuous fun q : BStr d × Par n => cubeD d q b :=
  (continuous_dU (ContinuousMap.id I) b).comp ((continuous_radV d).prodMk continuous_snd)

theorem continuous_cubeF : Continuous (cubeF d) :=
  continuous_genFD d (cubeD d) (fun _ _ k => (continuous_cubeD d k).continuousAt)
    (fun q hq k => dU_pos (ContinuousMap.id I) (radV d q.1, q.2) hq k)
    (fun q _ k => dU_le (ContinuousMap.id I) (radV d q.1, q.2) k)

theorem cubeF_tip {x : BStr d} (h : ∃ j, (rad (x j) : ℝ) = 0) (s : Par n) : cubeF d (x, s) = OnePoint.infty :=
  genFD_of_zero d _ (q := (x, s)) h

/-- **Blockwise linear equivariance** of the cube-parameter block family, at every cube parameter. -/
theorem cubeF_lin (g : (b : Fin n) → (V (d b)) ≃L[ℂ] (V (d b))) (x : BStr d) (s : Par n) :
    cubeF d (fun b => coneLin (g b) (x b), s) = OnePoint.map (fun w : BVec d => fun b => g b (w b)) (cubeF d (x, s)) := by
  have hrad : ∀ b, rad (coneLin (g b) (x b)) = rad (x b) := fun b => rad_coneLin (g b) (x b)
  have hR : radV d (fun b => coneLin (g b) (x b)) = radV d x := funext hrad
  have hE : cubeD d (fun b => coneLin (g b) (x b), s) = cubeD d (x, s) := by
    funext b; unfold cubeD; rw [hR]
  by_cases h : ∃ j, (rad (x j) : ℝ) = 0
  · obtain ⟨j, hj⟩ := h
    rw [cubeF, genFD_of_zero d _ (q := (fun b => coneLin (g b) (x b), s)) ⟨j, by rw [hrad]; exact hj⟩,
      genFD_of_zero d _ (q := (x, s)) ⟨j, hj⟩]
    rfl
  · push Not at h
    have h' : ∀ j, (rad ((fun b => coneLin (g b) (x b)) j) : ℝ) ≠ 0 := fun j => by rw [hrad]; exact h j
    rw [cubeF, genFD_of_pos d _ (q := (fun b => coneLin (g b) (x b), s)) h', genFD_of_pos d _ (q := (x, s)) h]
    show (OnePoint.some _ : OnePoint (BVec d)) = OnePoint.some _
    congr 1
    funext b
    have hc : coneSph (coneLin (g b) (x b)) = sphLin (g b) (coneSph (x b)) := coneSph_lin (g b) (x b)
    obtain ⟨w, hw⟩ : ∃ w : V (d b), coneSph (x b) = ↑w := by
      induction hh : coneSph (x b) using OnePoint.rec with
      | infty => exact absurd hh (coneSph_ne_infty _ (h b))
      | coe w => exact ⟨w, rfl⟩
    simp only [hE, hrad, hc, hw]
    show _ • finPt ((g b w : V (d b)) : OnePoint (V (d b))) = g b (_ • finPt (w : OnePoint (V (d b))))
    rw [finPt_coe, finPt_coe, map_smul]

end StableAdams.ArithmeticFractureSquare.Coherent
