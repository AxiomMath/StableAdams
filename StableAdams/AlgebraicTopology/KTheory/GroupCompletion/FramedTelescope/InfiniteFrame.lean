module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.FramePush
public import StableAdams.AlgebraicTopology.KTheory.Telescope.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.ArrowUnitary
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Frames of `F∞` pushed along `𝒯`, and the telescope point

* **`vF m V`**: an infinite frame `V : ℕ → Fin m → ℂ` as a value matrix; **`finf_val`**: the value
  of a point of `F∞(m)` is supported on some `[0, R) × [0, m)` and is an isometry;
* **`finfOf`**: a value isometry `W` supported on `[0, R) × [0, M)` is a point of `F∞(M)`;
* **`framePushF f V : F∞(M)`**: the push of `V ∈ F∞(m)` along an arrow `f : (m, n) → (M, N)` of `𝒯`;
  its value is `framePush f` of the value of `V` (**`vF_framePushF`**);
* **`qFun_vF`**: the projection `qInf` in value form; **`padSv_preP`**: prepending lines does not change the stable
  projection; hence **`telPt_push`**: the telescope point `stgT N ⟨M, qInf (framePushF f V)⟩` equals
  `stgT n ⟨m, qInf V⟩`. So the telescope point is constant along arrows of `𝒯`.
-/

noncomputable section

open Finset Matrix

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### Value matrices of infinite frames -/

/-- An infinite frame as a value matrix. -/
def vF (m : ℕ) (V : ℕ → Fin m → ℂ) : ℕ → ℕ → ℂ := fun i j => if h : j < m then V i ⟨j, h⟩ else 0

/-- A value matrix as an infinite frame. -/
def unvF (m : ℕ) (W : ℕ → ℕ → ℂ) : ℕ → Fin m → ℂ := fun i a => W i a

theorem unvF_vF (m : ℕ) (V : ℕ → Fin m → ℂ) : unvF m (vF m V) = V := by
  funext i a; simp [unvF, vF, a.2]

theorem vF_unvF {R m : ℕ} {W : ℕ → ℕ → ℂ} (hW : RS R m W) : vF m (unvF m W) = W := by
  funext i j
  simp only [vF, unvF]
  split_ifs with h
  · rfl
  · exact (hW i j (Or.inr (by omega))).symm

theorem vF_padF {m R : ℕ} (X : Frame m R) : RS R m (vF m (padF m R X)) := fun i j h => by
  simp only [vF, padF]
  split_ifs with h1 h2 <;> first | rfl | omega

theorem vF_iso_padF {m R : ℕ} (X : Frame m R) : mmV R (ctV (vF m (padF m R X))) (vF m (padF m R X)) = idV m := by
  funext j l
  have hX : X.1ᴴ * X.1 = 1 := X.2
  simp only [mmV, ctV, vF, padF, idV]
  by_cases hj : j < m <;> by_cases hl : l < m
  · have e := congrFun (congrFun hX ⟨j, hj⟩) ⟨l, hl⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.ext_iff] at e
    simp only [dite_eq_left hj, dite_eq_left hl]
    rw [← Fin.sum_univ_eq_sum_range (fun i => star (if h : i < R then X.1 ⟨i, h⟩ ⟨j, hj⟩ else 0) *
      (if h : i < R then X.1 ⟨i, h⟩ ⟨l, hl⟩ else 0))]
    simp only [Fin.is_lt, dite_eq_left, Fin.eta]
    rw [e]
    by_cases hjl : j = l
    · subst hjl; simp [hj]
    · simp [hjl]
  · simp [hj, hl] <;> omega
  · simp [hj, hl]
  · simp [hj, hl]

/-- **A value isometry is an infinite frame.** -/
theorem finf_mem {R M : ℕ} {W : ℕ → ℕ → ℂ} (hW : RS R M W) (hiso : mmV R (ctV W) W = idV M) :
    ∃ N, ∃ X : Frame M N, padF M N X = unvF M W := by
  let X : Matrix (Fin R) (Fin M) ℂ := Matrix.of fun i a => W i a
  have hX : Xᴴ * X = 1 := by
    ext a b
    have e := congrFun (congrFun hiso a) b
    simp only [mmV, ctV, idV] at e
    rw [← Fin.sum_univ_eq_sum_range (fun i => star (W i a) * W i b)] at e
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, X, Matrix.of_apply]
    rw [e]
    simp [a.2, Fin.ext_iff]
  refine ⟨R, ⟨X, hX⟩, ?_⟩
  funext i a
  simp only [padF, unvF]
  split_ifs with h
  · rfl
  · exact (hW i a (Or.inl (by omega))).symm

/-- **A value isometry as a point of `F∞(M)`.** -/
def finfOf {R M : ℕ} (W : ℕ → ℕ → ℂ) (hW : RS R M W) (hiso : mmV R (ctV W) W = idV M) : Finf M :=
  ⟨unvF M W, finf_mem hW hiso⟩

theorem finf_val (m : ℕ) (V : Finf m) : ∃ R, RS R m (vF m V.1) ∧ mmV R (ctV (vF m V.1)) (vF m V.1) = idV m := by
  obtain ⟨R, X, h⟩ := V.2
  exact ⟨R, h ▸ vF_padF X, h ▸ vF_iso_padF X⟩

/-! ### Pushing infinite frames -/

/-- **An infinite frame pushed along an arrow of `𝒯`.** -/
def framePushF (f : SMor) (hf : f.β = idV f.n) (V : Finf f.m) : Finf f.M :=
  ⟨unvF f.M (framePush f (vF f.m V.1)), by
    obtain ⟨R, hR, hiso⟩ := finf_val f.m V
    refine finf_mem (R := f.N - f.n + R) ?_ (framePush_iso f hf hR hiso)
    refine RS_add (RS_mmV (fun k l hk => RS_shV hR k l (Or.inl hk)) (colS (RS_ctV f.sα))) ?_
    exact RS_mmV (fun k l hk => RS_eW f.n f.N k l (Or.inl (by omega))) (colS (RS_ctV f.sφ))⟩

theorem vF_framePushF (f : SMor) (hf : f.β = idV f.n) (V : Finf f.m) :
    vF f.M (framePushF f hf V).1 = framePush f (vF f.m V.1) := by
  obtain ⟨R, hR, _⟩ := finf_val f.m V
  change vF f.M (unvF f.M (framePush f (vF f.m V.1))) = _
  refine vF_unvF (R := f.N - f.n + R) ?_
  refine RS_add (RS_mmV (fun k l hk => RS_shV hR k l (Or.inl hk)) (colS (RS_ctV f.sα))) ?_
  exact RS_mmV (fun k l hk => RS_eW f.n f.N k l (Or.inl (by omega))) (colS (RS_ctV f.sφ))

theorem finf_ext {m : ℕ} {V W : Finf m} (h : vF m V.1 = vF m W.1) : V = W := by
  apply Subtype.ext
  rw [← unvF_vF m V.1, ← unvF_vF m W.1, h]

/-! ### The projection in value form and the telescope point -/

theorem qFun_vF (m : ℕ) (V : Finf m) : (qInf V).1 = mmV m (vF m V.1) (ctV (vF m V.1)) := by
  rw [show (qInf V).1 = qFun V.1 from rfl]
  funext i j
  simp only [qFun, mmV, ctV, vF]
  rw [← Fin.sum_univ_eq_sum_range]
  simp

/-- The stable projection of a value matrix. -/
def padSv (k : ℕ) (A : ℕ → ℕ → ℂ) : ℤ → ℤ → ℂ := fun i j =>
  if 0 ≤ i + k ∧ 0 ≤ j + k then A (i + k).toNat (j + k).toNat else if i = j then 1 else 0

/-- **Prepending lines does not change the stable projection.** -/
theorem padSv_preP (k c : ℕ) (A : ℕ → ℕ → ℂ) : padSv (k + c) (preP c A) = padSv k A := by
  funext i j
  simp only [padSv, preP]
  by_cases h1 : 0 ≤ i + k ∧ 0 ≤ j + k
  · rw [ite_eq_left (by push_cast; omega), ite_eq_left h1, ite_eq_right (by omega)]
    congr 1 <;> omega
  · rw [ite_eq_right h1]
    by_cases h2 : 0 ≤ i + ((k + c : ℕ) : ℤ) ∧ 0 ≤ j + ((k + c : ℕ) : ℤ)
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right (by omega), ite_eq_right hij]
    · rw [ite_eq_right h2]

theorem padS_eq_padSv (k : ℕ) (P : Ginf k) : padS k P = padSv k P.1 := rfl

/-- **The telescope point is constant along arrows of `𝒯`.** -/
theorem telPt_push (f : SMor) (hf : f.β = idV f.n) (V : Finf f.m) :
    stgT f.N ⟨f.M, qInf (framePushF f hf V)⟩ = stgT f.n ⟨f.m, qInf V⟩ := by
  obtain ⟨R, hR, _⟩ := finf_val f.m V
  have hM : f.M = f.m + (f.N - f.n) := telArr_M_split f hf
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · change ((f.M : ℕ) : ℤ) - f.N = (f.m : ℤ) - f.n
    have := telArr_nN f hf
    omega
  · change padS f.M (qInf (framePushF f hf V)) = padS f.m (qInf V)
    rw [padS_eq_padSv, padS_eq_padSv, qFun_vF, qFun_vF, vF_framePushF, framePush_proj f hf hR]
    rw [show padSv f.M = padSv (f.m + (f.N - f.n)) by rw [← hM], padSv_preP]

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
