module

public import StableAdams.Topology.Grassmannian.Infinite
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Grassmannian.FrameBundle
import StableAdams.Topology.Grassmannian.InfiniteFrameContractible
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Matrix Set Function Topology
open scoped ComplexOrder
open StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.SequentialMappingCone.GrassmannianPadding

variable {n N : ℕ}

def scaleRow (a : ℂ) (V : Matrix (Fin (N + 1)) (Fin n) ℂ) :
    Matrix (Fin (N + 1)) (Fin n) ℂ :=
  fun i j ↦ if i = Fin.last N then a * V i j else V i j

theorem scaleRow_mulVec (a : ℂ) (V : Matrix (Fin (N + 1)) (Fin n) ℂ)
    (x : Fin n → ℂ) (i : Fin (N + 1)) :
    (scaleRow a V *ᵥ x) i =
      if i = Fin.last N then a * (V *ᵥ x) i else (V *ᵥ x) i := by
  by_cases hi : i = Fin.last N
  · simp [scaleRow, mulVec, dotProduct, hi, Finset.mul_sum, mul_assoc]
  · simp [scaleRow, mulVec, dotProduct, hi]

theorem scaleRow_mul (a : ℂ) (V : Matrix (Fin (N + 1)) (Fin n) ℂ)
    (D : Matrix (Fin n) (Fin n) ℂ) : scaleRow a (V * D) = scaleRow a V * D := by
  ext i j
  by_cases hi : i = Fin.last N
  · simp [scaleRow, Matrix.mul_apply, hi, Finset.mul_sum, mul_assoc]
  · simp [scaleRow, Matrix.mul_apply, hi]

theorem continuous_scaleRow : Continuous fun p : ℂ × Matrix (Fin (N + 1)) (Fin n) ℂ ↦
    scaleRow p.1 p.2 := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases hi : i = Fin.last N
  · simp only [scaleRow, hi, ite_true]
    fun_prop
  · simpa only [scaleRow, hi, ite_false] using continuous_snd.matrix_elem i j

theorem projection_mul_frame (V : Frame n (N + 1)) : qMat V.1 * V.1 = V.1 := by
  rw [qMat, Matrix.mul_assoc, show V.1ᴴ * V.1 = 1 from V.2, Matrix.mul_one]

theorem projection_mulVec (V : Frame n (N + 1)) (x : Fin n → ℂ) :
    qMat V.1 *ᵥ (V.1 *ᵥ x) = V.1 *ᵥ x := by
  rw [mulVec_mulVec, projection_mul_frame]

theorem frame_last_zero_of_projection_row_zero (V : Frame n (N + 1))
    (h : ∀ j, qMat V.1 (Fin.last N) j = 0) : ∀ j, V.1 (Fin.last N) j = 0 := by
  intro j
  have hj := congrArg (fun A : Matrix (Fin (N + 1)) (Fin n) ℂ ↦ A (Fin.last N) j)
    (projection_mul_frame V)
  simpa only [Matrix.mul_apply, h, zero_mul, Finset.sum_const_zero] using hj.symm

theorem scaleRow_injective (a : ℂ) (V : Frame n (N + 1))
    (ha : a ≠ 0 ∨ qMat V.1 (Fin.last N) (Fin.last N) ≠ 1) :
    Injective (scaleRow a V.1).mulVecLin := by
  have hker : ∀ x : Fin n → ℂ, scaleRow a V.1 *ᵥ x = 0 → x = 0 := by
    intro x hx
    have hw (i : Fin (N + 1)) (hi : i ≠ Fin.last N) : (V.1 *ᵥ x) i = 0 := by
      have hi' := congrFun hx i
      simpa only [scaleRow_mulVec, hi, ite_false, Pi.zero_apply] using hi'
    have hl : (V.1 *ᵥ x) (Fin.last N) = 0 := by
      rcases ha with ha | ha
      · have hh := congrFun hx (Fin.last N)
        simp only [scaleRow_mulVec, ite_true, Pi.zero_apply] at hh
        exact (mul_eq_zero.mp hh).resolve_left ha
      · have hh := congrFun (projection_mulVec V x) (Fin.last N)
        have hs : (qMat V.1 *ᵥ (V.1 *ᵥ x)) (Fin.last N) =
            qMat V.1 (Fin.last N) (Fin.last N) * (V.1 *ᵥ x) (Fin.last N) := by
          change (∑ j, qMat V.1 (Fin.last N) j * (V.1 *ᵥ x) j) = _
          apply Finset.sum_eq_single (Fin.last N)
          · intro j _ hj
            rw [hw j hj, mul_zero]
          · intro h
            exact False.elim (h (Finset.mem_univ _))
        rw [hs] at hh
        have he : (qMat V.1 (Fin.last N) (Fin.last N) - 1) *
            (V.1 *ᵥ x) (Fin.last N) = 0 := by rw [sub_mul, one_mul, hh, sub_self]
        exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ha)
    apply frame_injective V
    change V.1 *ᵥ x = V.1 *ᵥ 0
    rw [mulVec_zero]
    funext i
    by_cases hi : i = Fin.last N
    · simpa only [hi, Pi.zero_apply] using hl
    · exact hw i hi
  intro x y h
  have hxy : scaleRow a V.1 *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, show scaleRow a V.1 *ᵥ x = scaleRow a V.1 *ᵥ y from h, sub_self]
  exact sub_eq_zero.mp (hker (x - y) hxy)

theorem scaleRow_posDef (a : ℂ) (V : Frame n (N + 1))
    (ha : a ≠ 0 ∨ qMat V.1 (Fin.last N) (Fin.last N) ≠ 1) :
    ((scaleRow a V.1)ᴴ * scaleRow a V.1).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self _ (scaleRow_injective a V ha)

theorem appRow_dropRow_of_last_zero (V : Matrix (Fin (N + 1)) (Fin n) ℂ)
    (h : ∀ j, V (Fin.last N) j = 0) : appRow (dropRow V) = V := by
  ext i j
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simpa only [appRow_last] using (h j).symm
  · rw [appRow_castSucc]
    rfl

def dropFrame (V : Frame n (N + 1)) (h : ∀ j, V.1 (Fin.last N) j = 0) : Frame n N :=
  ⟨dropRow V.1, by
    have he := appRow_dropRow_of_last_zero V.1 h
    have hv : (appRow (dropRow V.1))ᴴ * appRow (dropRow V.1) = 1 := by rw [he]; exact V.2
    rw [appRow_conjTranspose, appCol_mul_appRow] at hv
    exact hv⟩

theorem aF_dropFrame (V : Frame n (N + 1)) (h : ∀ j, V.1 (Fin.last N) j = 0) :
    aF (dropFrame V h) = V := Subtype.ext (appRow_dropRow_of_last_zero V.1 h)

theorem projection_row_zero_iff (P : Grass n (N + 1)) :
    (∀ j, P.1 (Fin.last N) j = 0) ↔ P ∈ range (aG : Grass n N → Grass n (N + 1)) := by
  constructor
  · intro h
    obtain ⟨V, rfl⟩ := q_surjective P
    have hv := frame_last_zero_of_projection_row_zero V h
    refine ⟨q (dropFrame V hv), ?_⟩
    rw [← q_aF, aF_dropFrame]
  · rintro ⟨Q, rfl⟩ j
    exact appRow_last _ j

theorem isQuotientMap_q (n N : ℕ) : IsQuotientMap (q : Frame n N → Grass n N) := by
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen fun s ↦
    ⟨fun hs ↦ ?_, fun hs ↦ hs.preimage continuous_q⟩, q_surjective⟩
  refine isOpen_iff_forall_mem_open.mpr fun P hP ↦ ?_
  obtain ⟨V, hV⟩ := q_surjective P
  have hm : P ∈ chart V := hV ▸ mem_chart_self V
  refine ⟨Subtype.val '' (sec V ⁻¹' (q ⁻¹' s)), ?_, ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    change q (sec V r) ∈ s at hr
    rwa [q_sec] at hr
  · exact (isOpen_chart V).isOpenMap_subtype_val _ (hs.preimage (continuous_sec V))
  · refine ⟨⟨P, hm⟩, ?_, rfl⟩
    change q (sec V ⟨P, hm⟩) ∈ s
    rwa [q_sec]

end StableAdams.SequentialMappingCone.GrassmannianPadding
