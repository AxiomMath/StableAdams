module

public import StableAdams.Topology.Grassmannian.CWType.StabilizationRowScaling
public import StableAdams.Topology.Homotopy.Path.BoundarySquare
public import StableAdams.Topology.Grassmannian.ColumnSpaceProjection
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Measurability.Init
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.Topology.Homotopy.Telescope.Collapse
public import StableAdams.Topology.Grassmannian.FrameBundle
public import StableAdams.Topology.Grassmannian.InfiniteFrameContractible
public import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Matrix Set Function Topology unitInterval
open scoped ComplexOrder
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.PathModels

namespace StableAdams.SequentialMappingCone.GrassmannianPadding

variable {n N : ℕ}

def lastSize (P : Grass n (N + 1)) : ℝ := ‖P.1 (Fin.last N)‖

theorem lastSize_nonneg (P : Grass n (N + 1)) : 0 ≤ lastSize P := norm_nonneg _

theorem continuous_lastSize : Continuous (lastSize : Grass n (N + 1) → ℝ) := by
  apply Continuous.norm
  exact continuous_pi fun j ↦ continuous_subtype_val.matrix_elem (Fin.last N) j

theorem lastSize_eq_zero_iff (P : Grass n (N + 1)) :
    lastSize P = 0 ↔ P ∈ range (aG : Grass n N → Grass n (N + 1)) := by
  rw [lastSize, norm_eq_zero]
  exact (show P.1 (Fin.last N) = 0 ↔ ∀ j, P.1 (Fin.last N) j = 0 from
    ⟨fun h j ↦ congrFun h j, fun h ↦ funext h⟩).trans (projection_row_zero_iff P)

def cutoff (P : Grass n (N + 1)) : I := projI (3 - 4 * lastSize P)

theorem continuous_cutoff : Continuous (cutoff : Grass n (N + 1) → I) :=
  continuous_projI.comp (continuous_const.sub (continuous_const.mul continuous_lastSize))

def scalar (P : Grass n (N + 1)) (t : I) : ℂ :=
  ((1 - (t : ℝ) * (cutoff P : ℝ) : ℝ) : ℂ)

theorem continuous_scalar : Continuous fun p : Grass n (N + 1) × I ↦ scalar p.1 p.2 := by
  exact Complex.continuous_ofReal.comp (continuous_const.sub
    ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_subtype_val.comp (continuous_cutoff.comp continuous_fst))))

theorem scalar_zero (P : Grass n (N + 1)) : scalar P 0 = 1 := by simp [scalar]

theorem scalar_nonzero_or (V : Frame n (N + 1)) (t : I) :
    scalar (q V) t ≠ 0 ∨ qMat V.1 (Fin.last N) (Fin.last N) ≠ 1 := by
  by_cases hd : qMat V.1 (Fin.last N) (Fin.last N) = 1
  · left
    have hle : 1 ≤ lastSize (q V) := by
      have h := norm_le_pi_norm (qMat V.1 (Fin.last N)) (Fin.last N)
      simpa only [hd, norm_one, lastSize, q] using h
    have hc : cutoff (q V) = 0 := projI_of_nonpos (by linarith)
    simp [scalar, hc]
  · exact Or.inr hd

def framePush (V : Frame n (N + 1)) (t : I) : Grass n (N + 1) :=
  ⟨colQ (scaleRow (scalar (q V) t) V.1),
    colQ_mem (scaleRow_posDef _ V (scalar_nonzero_or V t))⟩

theorem continuous_framePush : Continuous fun p : Frame n (N + 1) × I ↦ framePush p.1 p.2 := by
  have hs : Continuous fun p : Frame n (N + 1) × I ↦ scalar (q p.1) p.2 :=
    continuous_scalar.comp (f := fun p : Frame n (N + 1) × I ↦ (q p.1, p.2))
      ((continuous_q.comp continuous_fst).prodMk continuous_snd)
  have hA : Continuous fun p : Frame n (N + 1) × I ↦ scaleRow (scalar (q p.1) p.2) p.1.1 :=
    continuous_scaleRow.comp (hs.prodMk (continuous_subtype_val.comp continuous_fst))
  exact (continuousOn_univ.mp (continuousOn_colQ _ hA.continuousOn (s := univ)
    (fun p _ ↦ scaleRow_posDef _ p.1 (scalar_nonzero_or p.1 p.2)))).subtype_mk _

theorem framePush_eq_of_q_eq (V W : Frame n (N + 1)) (h : q W = q V) (t : I) :
    framePush W t = framePush V t := by
  obtain ⟨u, hu⟩ := (q_eq_iff V W).mp h.symm
  have he : scaleRow (scalar (q W) t) W.1 =
      scaleRow (scalar (q V) t) V.1 * (u : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← hu, q_act]
    exact scaleRow_mul _ _ _
  apply Subtype.ext
  change colQ (scaleRow (scalar (q W) t) W.1) = colQ (scaleRow (scalar (q V) t) V.1)
  rw [he]
  exact colQ_mul (scaleRow_posDef _ V (scalar_nonzero_or V t)) _
    (by rw [← he]; exact scaleRow_posDef _ W (scalar_nonzero_or W t))

def pushFun (p : Grass n (N + 1) × I) : Grass n (N + 1) :=
  framePush (q_surjective p.1).choose p.2

theorem pushFun_q (V : Frame n (N + 1)) (t : I) : pushFun (q V, t) = framePush V t :=
  framePush_eq_of_q_eq V _ (q_surjective (q V)).choose_spec t

def push : C(Grass n (N + 1) × I, Grass n (N + 1)) :=
  ⟨pushFun, (isQuotientMap_q n (N + 1)).continuous_lift_prod_left
    (by simpa only [pushFun_q] using (continuous_framePush (n := n) (N := N)))⟩

theorem push_q (V : Frame n (N + 1)) (t : I) : push (q V, t) = framePush V t := pushFun_q V t

theorem scaleRow_one (V : Matrix (Fin (N + 1)) (Fin n) ℂ) : scaleRow 1 V = V := by
  ext i j
  simp only [scaleRow, one_mul, ite_self]

theorem colQ_frame (V : Frame n (N + 1)) : colQ V.1 = qMat V.1 := by
  unfold colQ normF
  rw [normalize_of_gram_one _ V.2]

theorem push_zero (P : Grass n (N + 1)) : push (P, 0) = P := by
  obtain ⟨V, rfl⟩ := q_surjective P
  rw [push_q]
  apply Subtype.ext
  change colQ (scaleRow (scalar (q V) 0) V.1) = qMat V.1
  rw [scalar_zero, scaleRow_one, colQ_frame]

theorem scaleRow_of_last_zero (a : ℂ) (V : Matrix (Fin (N + 1)) (Fin n) ℂ)
    (h : ∀ j, V (Fin.last N) j = 0) : scaleRow a V = V := by
  ext i j
  by_cases hi : i = Fin.last N
  · simp only [scaleRow, hi, ite_true, h, mul_zero]
  · simp only [scaleRow, hi, ite_false]

theorem push_fix (P : Grass n (N + 1))
    (hP : P ∈ range (aG : Grass n N → Grass n (N + 1))) (t : I) : push (P, t) = P := by
  have hr := (projection_row_zero_iff P).mpr hP
  obtain ⟨V, rfl⟩ := q_surjective P
  have hv := frame_last_zero_of_projection_row_zero V hr
  rw [push_q]
  apply Subtype.ext
  change colQ (scaleRow (scalar (q V) t) V.1) = qMat V.1
  rw [scaleRow_of_last_zero _ _ hv, colQ_frame]

theorem colQ_last_zero (A : Matrix (Fin (N + 1)) (Fin n) ℂ)
    (h : ∀ j, A (Fin.last N) j = 0) : ∀ j, colQ A (Fin.last N) j = 0 := by
  have hn : ∀ j, normF A (Fin.last N) j = 0 := by
    intro j
    simp only [normF, Matrix.mul_apply, h, zero_mul, Finset.sum_const_zero]
  intro j
  simp only [colQ, qMat, Matrix.mul_apply, hn, zero_mul, Finset.sum_const_zero]

theorem push_one_mem (P : Grass n (N + 1)) (hP : lastSize P < 1 / 2) :
    push (P, 1) ∈ range (aG : Grass n N → Grass n (N + 1)) := by
  have hc : cutoff P = 1 := projI_of_one_le (by linarith)
  have hs : scalar P 1 = 0 := by simp [scalar, hc]
  obtain ⟨V, rfl⟩ := q_surjective P
  rw [push_q]
  apply (projection_row_zero_iff _).mp
  change ∀ j, colQ (scaleRow (scalar (q V) 1) V.1) (Fin.last N) j = 0
  rw [hs]
  exact colQ_last_zero _ (fun j ↦ by simp [scaleRow])

end StableAdams.SequentialMappingCone.GrassmannianPadding
