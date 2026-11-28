module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.MinRadiusNormalization
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.ExtremeDecompositions
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.CollapsedFace
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.RadiusConeVector
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The n-ary collapse relation: `h_D` of the iterated actual tensor is the collapsed block face

For block dimensions `d b + 1` (`b : Fin (n+1)`) and points `X b ∈ |D^{d b + 1}(ℂ)^{an}|`:

* `gradeN`, `tensN`: the iterated actual realized `(𝒟, GL)` tensor `X 0 ⊗ (X 1 ⊗ (⋯ ⊗ X n))`;
* `concatN`: iterated `Fin.append` of block vectors; `inf'_fin_succ`;
* **`rad_tensN`**: its radius (in the mapping-cone coordinate `xrMC`) is `min_b r_b`;
* **`cvec_tensN`**: its cone vector is the concatenation of the block cone vectors (all radii positive);
* `coneSph_eq_cvec`: every cone point is determined by its radius and cone vector;
* **`dXr_tensN_eq_blockF`**: `h_D (X 0 ⊗ ⋯ ⊗ X n)` is the flattened all-collapsed face of the `(n+1)`-block family at
  `(xrMC (X b))_b`, on all points — the n-ary substitution relation of the W-construction.
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

/-- The total dimension minus one of a block string. -/
def gradeN : (n : ℕ) → (Fin (n + 1) → ℕ) → ℕ
  | 0, d => d 0
  | n + 1, d => d 0 + 1 + gradeN n (Fin.tail d)

/-- **The iterated actual realized tensor.** -/
def tensN : (n : ℕ) → (d : Fin (n + 1) → ℕ) → (∀ b, dglBlock.Xr (d b + 1)) → dglBlock.Xr (gradeN n d + 1)
  | 0, _, X => X 0
  | n + 1, d, X => dglBlock.tXR (d 0 + 1) (gradeN n (Fin.tail d) + 1) (X 0)
      (tensN n (Fin.tail d) fun b : Fin (n + 1) => (X b.succ : dglBlock.Xr (Fin.tail d b + 1)))

/-- Iterated concatenation of block vectors. -/
def concatN : (n : ℕ) → (d : Fin (n + 1) → ℕ) → (∀ b, Fin (d b + 1) → ℂ) → Fin (gradeN n d + 1) → ℂ
  | 0, _, w => w 0
  | n + 1, d, w => show Fin (gradeN (n + 1) d + 1) → ℂ from
      Fin.append (m := d 0 + 1) (n := gradeN n (Fin.tail d) + 1) (w 0)
        (concatN n (Fin.tail d) fun b : Fin (n + 1) => (w b.succ : Fin (Fin.tail d b + 1) → ℂ))

lemma inf'_fin_succ {n : ℕ} (f : Fin (n + 2) → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (Finset.univ.inf' Finset.univ_nonempty fun b : Fin (n + 1) => f b.succ) := by
  apply le_antisymm
  · exact le_min (Finset.inf'_le _ (Finset.mem_univ 0))
      (Finset.le_inf' _ _ fun b _ => Finset.inf'_le _ (Finset.mem_univ _))
  · refine Finset.le_inf' _ _ fun b _ => ?_
    induction b using Fin.cases with
    | zero => exact min_le_left _ _
    | succ b => exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ b))

lemma inf'_one (f : Fin 1 → ℝ) : Finset.univ.inf' Finset.univ_nonempty f = f 0 := by
  apply le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
  refine Finset.le_inf' _ _ fun b _ => ?_
  rw [Fin.fin_one_eq_zero b]

/-- **The radius of the iterated tensor is the minimum of the radii.** -/
theorem rad_tensN : ∀ (n : ℕ) (d : Fin (n + 1) → ℕ) (X : ∀ b, dglBlock.Xr (d b + 1)),
    (rad (n := gradeN n d + 1) (xrMC (gradeN n d) (tensN n d X)) : ℝ) =
      Finset.univ.inf' Finset.univ_nonempty fun b => (rad (n := d b + 1) (xrMC (d b) (X b)) : ℝ)
  | 0, d, X => (inf'_one (fun b => (rad (n := d b + 1) (xrMC (d b) (X b)) : ℝ))).symm
  | n + 1, d, X => by
    rw [inf'_fin_succ]
    have h1 := rad_xrMC_tXR (X 0) (tensN n (Fin.tail d) fun b : Fin (n + 1) => (X b.succ : dglBlock.Xr (Fin.tail d b + 1)))
    exact h1.trans (congrArg (min _) (rad_tensN n (Fin.tail d) _))

lemma inf'_pos_iff {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ b, 0 ≤ f b) :
    Finset.univ.inf' Finset.univ_nonempty f ≠ 0 ↔ ∀ b, f b ≠ 0 := by
  constructor
  · intro h b hb
    apply h
    exact le_antisymm (hb ▸ Finset.inf'_le _ (Finset.mem_univ b)) (Finset.le_inf' _ _ fun b _ => hf b)
  · intro h
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    rw [hb]; exact h b

/-- **The cone vector of the iterated tensor is the concatenation** (all radii positive). -/
theorem cvec_tensN : ∀ (n : ℕ) (d : Fin (n + 1) → ℕ) (X : ∀ b, dglBlock.Xr (d b + 1)),
    (∀ b, (rad (n := d b + 1) (xrMC (d b) (X b)) : ℝ) ≠ 0) →
    cvec (n := gradeN n d + 1) (xrMC (gradeN n d) (tensN n d X)) =
      concatN n d fun b => cvec (n := d b + 1) (xrMC (d b) (X b))
  | 0, d, X, _ => rfl
  | n + 1, d, X, h => by
    have hT : (rad (n := gradeN n (Fin.tail d) + 1) (xrMC (gradeN n (Fin.tail d))
        (tensN n (Fin.tail d) fun b : Fin (n + 1) => (X b.succ : dglBlock.Xr (Fin.tail d b + 1)))) : ℝ) ≠ 0 := by
      have := rad_tensN n (Fin.tail d) fun b : Fin (n + 1) => (X b.succ : dglBlock.Xr (Fin.tail d b + 1))
      rw [this]
      exact (inf'_pos_iff _ (fun b => (rad _).2.1)).2 fun b => h b.succ
    have h1 := cvec_xrMC_tXR (X 0)
      (tensN n (Fin.tail d) fun b : Fin (n + 1) => (X b.succ : dglBlock.Xr (Fin.tail d b + 1))) (h 0) hT
    rw [cvec_tensN n (Fin.tail d) _ fun b => h b.succ] at h1
    exact h1

/-- **A cone point is determined by its radius and cone vector.** -/
theorem coneSph_eq_cvec {k : ℕ} (z : StableAdams.SimplicialSpaceRealization.MCone (iota k)) :
    coneSph z = if (rad z : ℝ) = 0 then OnePoint.infty else ↑((((rad z : ℝ))⁻¹ : ℂ) • cvec z) := by
  by_cases h : (rad z : ℝ) = 0
  · simp only [h, ↓reduceIte]
    exact coneSph_of_rad_zero _ h
  · simp only [h, ↓reduceIte]
    obtain ⟨w, hw⟩ : ∃ w : V k, coneSph z = ↑w := by
      induction hc : coneSph z using OnePoint.rec with
      | infty => exact absurd hc (coneSph_ne_of_rad _ h)
      | coe w => exact ⟨w, rfl⟩
    unfold cvec
    rw [hw, finPt_coe, smul_smul, inv_mul_cancel₀ (by exact_mod_cast h), one_smul]

lemma concatN_smul : ∀ (n : ℕ) (d : Fin (n + 1) → ℕ) (c : ℂ) (w : ∀ b, Fin (d b + 1) → ℂ),
    concatN n d (fun b => c • w b) = c • concatN n d w
  | 0, _, _, _ => rfl
  | n + 1, d, c, w => by
    show Fin.append (c • w 0) (concatN n (Fin.tail d) fun b : Fin (n + 1) => (c • w b.succ : Fin (Fin.tail d b + 1) → ℂ)) =
      c • Fin.append (w 0) (concatN n (Fin.tail d) fun b : Fin (n + 1) => (w b.succ : Fin (Fin.tail d b + 1) → ℂ))
    have e := concatN_smul n (Fin.tail d) c (fun b : Fin (n + 1) => (w b.succ : Fin (Fin.tail d b + 1) → ℂ))
    erw [e, ← append_smul]

variable {n : ℕ} (d : Fin (n + 1) → ℕ) (m : Fin (n + 1) → ℕ)
  (C : (l : Fin (n + 1)) → Fin (m l + 1) → Finset (Fin (n + 1))) (hmem : ∀ l i, l ∈ C l i)
  (hroot : ∀ l, C l (Fin.last (m l)) = Finset.univ)

/-- Flattening `∏_b ℂ^{d b + 1}` to `ℂ^{gradeN + 1}`. -/
abbrev flatN (w : BVec (fun b => d b + 1)) : Fin (gradeN n d + 1) → ℂ := concatN n d w

include hroot in
/-- **The n-ary substitution relation: `h_D` of the iterated actual tensor is the collapsed `(n+1)`-block face**, on
all points. -/
theorem dXr_tensN_eq_blockF (X : ∀ b, dglBlock.Xr (d b + 1)) :
    dXr (gradeN n d) (tensN n d X) =
      OnePoint.map (flatN d) (blockF (fun b => d b + 1) m C hmem
        ((fun b => (xrMC (d b) (X b) : StableAdams.SimplicialSpaceRealization.MCone (iota (d b + 1)))), fun _ _ => 0)) := by
  have hb := blockF_zero_gen (fun b => d b + 1) m C hmem hroot
    (fun b => (xrMC (d b) (X b) : StableAdams.SimplicialSpaceRealization.MCone (iota (d b + 1))))
  erw [hb]
  refine (dXr_eq_coneSph_xrMC _ _).trans ((coneSph_eq_cvec (k := gradeN n d + 1) _).trans ?_)
  have hr := rad_tensN n d X
  have hc := cvec_tensN n d X
  generalize (xrMC (gradeN n d) (tensN n d X) : StableAdams.SimplicialSpaceRealization.MCone (iota (gradeN n d + 1))) = z at hr hc ⊢
  rw [hr]
  have hnn : ∀ b, (0 : ℝ) ≤ rad (n := d b + 1) (xrMC (d b) (X b)) := fun b => (rad _).2.1
  by_cases h : ∃ b, (rad (n := d b + 1) (xrMC (d b) (X b)) : ℝ) = 0
  · have h' : (Finset.univ.inf' Finset.univ_nonempty fun b => (rad (n := d b + 1) (xrMC (d b) (X b)) : ℝ)) = 0 := by
      by_contra hc'
      obtain ⟨b, hb⟩ := h
      exact (inf'_pos_iff _ hnn).1 hc' b hb
    simp only [h', h, ↓reduceIte]
    rfl
  · have hall : ∀ b, (rad (n := d b + 1) (xrMC (d b) (X b)) : ℝ) ≠ 0 := fun b hb => h ⟨b, hb⟩
    have h' := (inf'_pos_iff _ hnn).2 hall
    simp only [h', h, ↓reduceIte]
    rw [hc hall]
    show _ = (OnePoint.some (concatN n d _) : OnePoint (Fin (gradeN n d + 1) → ℂ))
    rw [concatN_smul, Complex.ofReal_inv]

end StableAdams.ArithmeticFractureSquare.Coherent
