module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.MinRadiusNormalization
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.ExtremeDecompositions
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Radius and cone vector of the actual `(𝒟, GL)` tensor

* **`rad_xrMC_tXR`**: the realized tensor has radius `min (r_X) (r_Y)` in the mapping-cone coordinate, on all
  points;
* **`cvec_xrMC_tXR`**: when both radii are positive its cone vector is the concatenation `cvec X ‖ cvec Y`.

Together with `dXr_tXR` this determines the cone point of `X ⊗ Y` from those of `X` and `Y` (the min-radius
disk tensor), the input for the n-ary collapse relation by induction.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories GradedPermCat
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable {i j : ℕ}

lemma xrMC_mkR_eq {k : ℕ} (s : SimplexCategory) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s)
    (z : GradedPermCat.XP PDGL (k + 1) (op s)) :
    xrMC k (dglBlock.mkR s z t) = StableAdams.SimplicialSpaceRealization.fwdFun (punctIncl (k + 1)) s
      (Sum.map id (Sum.map id (Prod.map (StableAdams.AlgebraicPermutativeCategories.labHomeo s) id)) (DPtHomeo (k + 1) s (asD z)), t) := by
  rw [xrMC_mkR]
  exact congrArg (fun w => StableAdams.SimplicialSpaceRealization.fwdFun (punctIncl (k + 1)) s (w, t)) (DConeHomeo_eq (asD z))

/-- **The radius of the realized tensor is the minimum of the radii.** -/
theorem rad_xrMC_tXR (X : dglBlock.Xr (i + 1)) (Y : dglBlock.Xr (j + 1)) :
    (rad (n := i + 1 + j + 1) (xrMC (i + 1 + j) (dglBlock.tXR (i + 1) (j + 1) X Y)) : ℝ) =
      min (rad (n := i + 1) (xrMC i X) : ℝ) (rad (n := j + 1) (xrMC j Y) : ℝ) := by
  obtain ⟨s, t, x, y, rfl, rfl⟩ := BlockPres.common2 (B := dglBlock) X Y
  rw [BlockPres.tXR_mk]
  obtain ⟨p, rfl⟩ : ∃ p, x = dPtG i s p := ⟨DPtHomeo (i + 1) s x, ((DPtHomeo (i + 1) s).symm_apply_apply x).symm⟩
  obtain ⟨q, rfl⟩ : ∃ q, y = dPtG j s q := ⟨DPtHomeo (j + 1) s y, ((DPtHomeo (j + 1) s).symm_apply_apply y).symm⟩
  have hb0 : ∀ {k : ℕ}, (rad (n := k + 1) (xrMC k (dglBlock.mkR s (dPtG k s (Sum.inl ())) t)) : ℝ) = 0 :=
    fun {k} => by
      rw [xrMC_mkR_eq, Homeomorph.apply_symm_apply]; rfl
  have hnn : ∀ {k : ℕ} (w : StableAdams.SimplicialSpaceRealization.MCone (iota (k + 1))), 0 ≤ (rad w : ℝ) := fun w => (rad w).2.1
  rcases p with ⟨⟩ | c
  · rw [xrMC_mkR_eq (k := i + 1 + j)]
    erw [tXAn_D_base_left (i := i) (j := j) (dPtG j s q)]
    show (0 : ℝ) = _
    rw [hb0]
    exact (min_eq_left (hnn _)).symm
  rcases q with ⟨⟩ | c'
  · rw [xrMC_mkR_eq (k := i + 1 + j)]
    erw [tXAn_D_base_right (i := i) (j := j) (dPtG i s (Sum.inr c))]
    show (0 : ℝ) = _
    rw [hb0]
    exact (min_eq_right (hnn _)).symm
  rw [xrMC_dPt (i := i) c t, xrMC_dPt (i := j) c' t, rad_ptMC, rad_ptMC]
  have hmin : StableAdams.SimplicialSpaceRealization.tau (labelMin (labOfN c) (labOfN c')) t = min (radC c t) (radC c' t) :=
    tau_labelMin _ _ t
  change (rad (n := i + 1 + j + 1) (xrMC (i + 1 + j)
    (dglBlock.mkR s (tXAn (P := PDGL) (i := i + 1) (j := j + 1) (dPt i s c) (dPt j s c')) t)) : ℝ) = _
  rw [xrMC_mkR_eq (k := i + 1 + j)]
  rcases DPtHomeo_tXAn c c' with ⟨h1, he⟩ | ⟨l, v, hl, hv, he⟩
  · erw [he]
    have h1' : min (radC c t) (radC c' t) = 1 := by rw [← hmin, tau_const1 h1]
    show (1 : ℝ) = _
    rw [show min (radC c t : ℝ) (radC c' t : ℝ) = ((min (radC c t) (radC c' t) : I) : ℝ) from rfl, h1']
    rfl
  · erw [he]
    show ((StableAdams.SimplicialSpaceRealization.tau l.1 t : I) : ℝ) = _
    rw [hl, hmin]; rfl

/-- **The cone vector of the realized tensor is the concatenation** (positive radii). -/
theorem cvec_xrMC_tXR (X : dglBlock.Xr (i + 1)) (Y : dglBlock.Xr (j + 1))
    (hX : (rad (n := i + 1) (xrMC i X) : ℝ) ≠ 0) (hY : (rad (n := j + 1) (xrMC j Y) : ℝ) ≠ 0) :
    cvec (n := i + 1 + j + 1) (xrMC (i + 1 + j) (dglBlock.tXR (i + 1) (j + 1) X Y)) =
      Fin.append (cvec (n := i + 1) (xrMC i X)) (cvec (n := j + 1) (xrMC j Y)) := by
  have hr := rad_xrMC_tXR X Y
  have hm : (rad (n := i + 1 + j + 1) (xrMC (i + 1 + j) (dglBlock.tXR (i + 1) (j + 1) X Y)) : ℝ) ≠ 0 := by
    rw [hr]
    rcases min_choice (rad (n := i + 1) (xrMC i X) : ℝ) (rad (n := j + 1) (xrMC j Y) : ℝ) with h | h <;> rw [h]
    · exact hX
    · exact hY
  have hS := dXr_tXR X Y
  rw [dXr_eq_coneSph_xrMC] at hS
  unfold tensorSph at hS
  have hn : ¬ ((rad (n := i + 1) (xrMC i X) : ℝ) = 0 ∨ (rad (n := j + 1) (xrMC j Y) : ℝ) = 0) := by
    rintro (h | h)
    · exact hX h
    · exact hY h
  simp only [hn, ↓reduceIte] at hS
  unfold cvec
  rw [hS, finPt_coe, hr, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (by
    rcases min_choice (rad (n := i + 1) (xrMC i X) : ℝ) (rad (n := j + 1) (xrMC j Y) : ℝ) with h | h <;> rw [h]
    · exact hX
    · exact hY), Complex.ofReal_one, one_smul]
  rfl

end StableAdams.ArithmeticFractureSquare.Coherent
