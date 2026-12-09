module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import StableAdams.Topology.Algebra.UnitaryGroup.CoordinateStabilizer
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite frames, finite Grassmannians and their stabilizations

For `n N : ℕ`:

* `Frame n N`: the `N × n` complex matrices `V` with `Vᴴ V = 1` (orthonormal `n`-frames in `ℂ^N`), with the
  subspace topology of the finite-product topology; `Grass n N`: the rank-`n` self-adjoint idempotent
  `N × N` matrices;
* `q V = V Vᴴ`: continuous (`continuous_q`), lands in `Grass n N` (`qMat_mem`, rank by
  `rank_self_mul_conjTranspose`), invariant under the right action `V · u = V u` of `U(n)`
  (`q_act`), whose fibres are exactly the `U(n)`-orbits (`q_eq_iff`, transition `u = Vᴴ W`) and on which the
  action is free (`act_free`);
* rank and dimension boundary cases: `Frame 0 N` is a single point, `Grass 0 N = {0}`, `Frame n N` is empty
  for `N < n` (in particular `Frame (n+1) 0`);
* the **ambient maps** `aF V = [V; 0]`, `aG P = diag(P, 0)` and the **prepend-unit stabilizations**
  `sF V = diag(1, V)`, `sG P = diag(1, P)`, `sU u = diag(1, u)` with the strict squares
  `sF ∘ aF = aF ∘ sF`, `sG ∘ aG = aG ∘ sG`, `q ∘ sF = sG ∘ q`, `q ∘ aF = aG ∘ q` and
  `sF (V u) = sF V · sU u`;
* the **append-unit** forms are the prepend-unit forms reindexed by the rotation `R = finRotate`;
* `sU` **is the block embedding** `extU 0` at `i₀ = 0` transported along `Fin n ≃ Kap 0`,
  `j ↦ j + 1`, and the bar map `singBarMap sU` is `singBarMap (reindex) ≫ jMap 0`;
* **ordered block sums** `V ⊕ W` (`fromBlocks` transported by `finSumFinEquiv`), compatible with `q`, the
  unitary block sum, rank additivity, and with the stabilization: `sF V = (1 ⊕ V)` transported along
  `1 + N = N + 1`.
-/

noncomputable section

open Matrix CategoryTheory
open scoped ComplexOrder

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### Unitary groups and reindexing -/

theorem reU_mem {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (u : UG ι) :
    (u : Matrix ι ι ℂ).submatrix e.symm e.symm ∈ unitary (Matrix κ κ ℂ) := by
  refine Matrix.mem_unitaryGroup_iff'.2 ?_
  rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, ← star_eq_conjTranspose,
    Unitary.star_mul_self_of_mem u.2, submatrix_one_equiv]

/-- Reindexing a unitary matrix along an equivalence of index types. -/
def reU {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    UG ι →* UG κ where
  toFun u := ⟨(u : Matrix ι ι ℂ).submatrix e.symm e.symm, reU_mem e u⟩
  map_one' := Subtype.ext (submatrix_one_equiv _)
  map_mul' u v := Subtype.ext (by
    change ((u : Matrix ι ι ℂ) * v).submatrix e.symm e.symm = _
    exact (submatrix_mul_equiv _ _ _ _ _).symm)

theorem reU_coe {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (u : UG ι) :
    (reU e u : Matrix κ κ ℂ) = (u : Matrix ι ι ℂ).submatrix e.symm e.symm := rfl

theorem continuous_reU {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    Continuous (reU e) := by
  change Continuous fun u : UG ι => (⟨(u : Matrix ι ι ℂ).submatrix e.symm e.symm, reU_mem e u⟩ : UG κ)
  exact Continuous.subtype_mk (continuous_subtype_val.matrix_submatrix _ _) _

/-! ### Frames and projections -/

variable {n N : ℕ}

/-- **Orthonormal `n`-frames in `ℂ^N`**: `Vᴴ V = 1`. -/
def Frame (n N : ℕ) : Set (Matrix (Fin N) (Fin n) ℂ) := {V | Vᴴ * V = 1}

/-- **The rank-`n` orthogonal projections in `ℂ^N`.** -/
def Grass (n N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ) := {P | IsStarProjection P ∧ P.rank = n}

/-- The projection of a frame onto its span. -/
def qMat (V : Matrix (Fin N) (Fin n) ℂ) : Matrix (Fin N) (Fin N) ℂ := V * Vᴴ

theorem frame_rank {V : Matrix (Fin N) (Fin n) ℂ} (hV : V ∈ Frame n N) : V.rank = n := by
  have h := rank_conjTranspose_mul_self V
  rw [show Vᴴ * V = 1 from hV, rank_one, Fintype.card_fin] at h
  exact h.symm

theorem qMat_isStarProjection {V : Matrix (Fin N) (Fin n) ℂ} (hV : V ∈ Frame n N) :
    IsStarProjection (qMat V) := by
  refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
  · change V * Vᴴ * (V * Vᴴ) = V * Vᴴ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, show Vᴴ * V = 1 from hV, Matrix.one_mul]
  · change star (V * Vᴴ) = V * Vᴴ
    rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

theorem qMat_rank {V : Matrix (Fin N) (Fin n) ℂ} (hV : V ∈ Frame n N) : (qMat V).rank = n :=
  (rank_self_mul_conjTranspose V).trans (frame_rank hV)

theorem qMat_mem {V : Matrix (Fin N) (Fin n) ℂ} (hV : V ∈ Frame n N) : qMat V ∈ Grass n N :=
  ⟨qMat_isStarProjection hV, qMat_rank hV⟩

/-- **The projection map** `q : F(n,N) → G(n,N)`, `V ↦ V Vᴴ`. -/
def q (V : Frame n N) : Grass n N := ⟨qMat V.1, qMat_mem V.2⟩

theorem continuous_qMat : Continuous (qMat : Matrix (Fin N) (Fin n) ℂ → _) :=
  continuous_id.matrix_mul continuous_id.matrix_conjTranspose

theorem continuous_q : Continuous (q : Frame n N → Grass n N) :=
  (continuous_qMat.comp continuous_subtype_val).subtype_mk _

/-! ### The right action of `U(n)` -/

theorem act_mem {V : Matrix (Fin N) (Fin n) ℂ} (hV : V ∈ Frame n N) (u : UG (Fin n)) :
    V * (u : Matrix (Fin n) (Fin n) ℂ) ∈ Frame n N := by
  change (V * (u : Matrix (Fin n) (Fin n) ℂ))ᴴ * (V * (u : Matrix (Fin n) (Fin n) ℂ)) = 1
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, show Vᴴ * V = 1 from hV, Matrix.one_mul,
    ← star_eq_conjTranspose, Unitary.coe_star_mul_self]

/-- **The right action** `V · u = V u`. -/
def act (V : Frame n N) (u : UG (Fin n)) : Frame n N := ⟨V.1 * (u : Matrix (Fin n) (Fin n) ℂ), act_mem V.2 u⟩

theorem act_coe (V : Frame n N) (u : UG (Fin n)) : (act V u).1 = V.1 * (u : Matrix (Fin n) (Fin n) ℂ) := rfl

theorem act_one (V : Frame n N) : act V 1 = V := Subtype.ext ((act_coe V 1).trans (Matrix.mul_one _))

theorem act_mul (V : Frame n N) (u v : UG (Fin n)) : act V (u * v) = act (act V u) v :=
  Subtype.ext ((act_coe V (u * v)).trans (Matrix.mul_assoc _ _ _).symm)

theorem continuous_act : Continuous fun p : Frame n N × UG (Fin n) => act p.1 p.2 := by
  change Continuous fun p : Frame n N × UG (Fin n) =>
    (⟨p.1.1 * (p.2 : Matrix (Fin n) (Fin n) ℂ), act_mem p.1.2 p.2⟩ : Frame n N)
  exact ((continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- **`q` is `U(n)`-invariant.** -/
theorem q_act (V : Frame n N) (u : UG (Fin n)) : q (act V u) = q V := by
  apply Subtype.ext
  change V.1 * (u : Matrix (Fin n) (Fin n) ℂ) * (V.1 * (u : Matrix (Fin n) (Fin n) ℂ))ᴴ = V.1 * V.1ᴴ
  have hu : (u : Matrix (Fin n) (Fin n) ℂ) * (u : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem u.2
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (V.1ᴴ), hu, Matrix.one_mul]

theorem transition_mem (V W : Frame n N) (h : q V = q W) :
    V.1ᴴ * W.1 ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
  have hq : V.1 * V.1ᴴ = W.1 * W.1ᴴ := congrArg Subtype.val h
  have hW : W.1ᴴ * W.1 = 1 := W.2
  have hV : V.1ᴴ * V.1 = 1 := V.2
  refine Matrix.mem_unitaryGroup_iff'.2 ?_
  rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  calc W.1ᴴ * V.1 * (V.1ᴴ * W.1) = W.1ᴴ * (V.1 * V.1ᴴ) * W.1 := by simp only [Matrix.mul_assoc]
    _ = W.1ᴴ * (W.1 * W.1ᴴ) * W.1 := by rw [hq]
    _ = (W.1ᴴ * W.1) * (W.1ᴴ * W.1) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hW, Matrix.one_mul]

/-- **The transition function** `u = Vᴴ W` between two frames with the same span. -/
def transition (V W : Frame n N) (h : q V = q W) : UG (Fin n) := ⟨V.1ᴴ * W.1, transition_mem V W h⟩

theorem act_transition (V W : Frame n N) (h : q V = q W) : act V (transition V W h) = W := by
  apply Subtype.ext
  change V.1 * (V.1ᴴ * W.1) = W.1
  have hq : V.1 * V.1ᴴ = W.1 * W.1ᴴ := congrArg Subtype.val h
  rw [← Matrix.mul_assoc, hq, Matrix.mul_assoc, show W.1ᴴ * W.1 = 1 from W.2, Matrix.mul_one]

/-- **The fibres of `q` are exactly the `U(n)`-orbits.** -/
theorem q_eq_iff (V W : Frame n N) : q V = q W ↔ ∃ u, act V u = W :=
  ⟨fun h => ⟨transition V W h, act_transition V W h⟩, fun ⟨u, hu⟩ => hu ▸ (q_act V u).symm⟩

/-- The orbit element is unique. -/
theorem act_unique (V : Frame n N) (u v : UG (Fin n)) (h : act V u = act V v) : u = v := by
  have h1 := congrArg (fun W : Frame n N => V.1ᴴ * W.1) h
  change V.1ᴴ * (V.1 * (u : Matrix (Fin n) (Fin n) ℂ)) = V.1ᴴ * (V.1 * (v : Matrix (Fin n) (Fin n) ℂ)) at h1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show V.1ᴴ * V.1 = 1 from V.2, Matrix.one_mul,
    Matrix.one_mul] at h1
  exact Subtype.ext h1

/-! ### Boundary cases -/

/-- `F(0, N)` is a single point. -/
instance (N : ℕ) : Unique (Frame 0 N) where
  default := ⟨0, Subsingleton.elim _ _⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

/-- `G(0, N) = {0}`. -/
theorem grass_zero (N : ℕ) (P : Matrix (Fin N) (Fin N) ℂ) : P ∈ Grass 0 N ↔ P = 0 := by
  constructor
  · rintro ⟨_, h⟩
    have h1 : LinearMap.range P.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 ((Matrix.finrank_range_mulVecLin P).trans h)
    have h2 : P.mulVecLin = 0 := LinearMap.range_eq_bot.1 h1
    ext i j
    have h3 := congrArg (fun f : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) => f (Pi.single j 1) i) h2
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h3
  · rintro rfl
    exact ⟨IsStarProjection.zero _, rank_zero⟩

/-- `G(n, N)` is empty for `N < n`. -/
theorem grass_empty (h : N < n) : IsEmpty (Grass n N) :=
  ⟨fun P => by
    have := P.2.2.symm.trans_le (rank_le_height P.1)
    omega⟩

/-! ### Rank of idempotents is the trace -/

theorem rank_eq_trace {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (h : IsIdempotentElem P) :
    (P.rank : ℂ) = P.trace := by
  have hl : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P * Matrix.toLin' P = Matrix.toLin' P
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h.eq]
  rw [← Matrix.trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).2 hl).trace]
  exact congrArg Nat.cast (Matrix.finrank_range_mulVecLin P).symm

theorem rank_eq_of_trace {N M : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (k : ℕ) (h : Q.trace = P.trace + k) :
    Q.rank = P.rank + k := by
  have := (rank_eq_trace hQ).trans (h.trans (by rw [← rank_eq_trace hP])) 
  exact_mod_cast this

/-! ### Prepend-unit stabilization `diag(1, A)` -/

/-- `diag(1, A)`. -/
def pre {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) : Matrix (Fin (m + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun i j => Fin.cases (motive := fun _ => ℂ) (Fin.cases (motive := fun _ => ℂ) 1 (fun _ => 0) j)
    (fun i' => Fin.cases (motive := fun _ => ℂ) 0 (fun j' => A i' j') j) i

section Pre

variable {m k l : ℕ}

@[simp] theorem pre_zero_zero (A : Matrix (Fin m) (Fin k) ℂ) : pre A 0 0 = 1 := rfl
@[simp] theorem pre_zero_succ (A : Matrix (Fin m) (Fin k) ℂ) (j : Fin k) : pre A 0 j.succ = 0 := rfl
@[simp] theorem pre_succ_zero (A : Matrix (Fin m) (Fin k) ℂ) (i : Fin m) : pre A i.succ 0 = 0 := rfl
@[simp] theorem pre_succ_succ (A : Matrix (Fin m) (Fin k) ℂ) (i : Fin m) (j : Fin k) :
    pre A i.succ j.succ = A i j := rfl

theorem pre_mul (A : Matrix (Fin m) (Fin k) ℂ) (B : Matrix (Fin k) (Fin l) ℂ) :
    pre A * pre B = pre (A * B) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem pre_conjTranspose (A : Matrix (Fin m) (Fin k) ℂ) : (pre A)ᴴ = pre Aᴴ := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem pre_one : pre (1 : Matrix (Fin k) (Fin k) ℂ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem pre_zero_mat : pre (0 : Matrix (Fin m) (Fin k) ℂ) 0 0 = 1 := rfl

theorem trace_pre (A : Matrix (Fin k) (Fin k) ℂ) : (pre A).trace = A.trace + 1 := by
  simp [Matrix.trace, Fin.sum_univ_succ, add_comm]

theorem continuous_pre : Continuous (pre : Matrix (Fin m) (Fin k) ℂ → _) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_apply j).comp (continuous_apply i)

end Pre

/-! ### Appended zero rows and columns: the ambient maps -/

/-- `[A; 0]`. -/
def appRow {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) : Matrix (Fin (m + 1)) (Fin k) ℂ :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => ℂ) 0 (fun i' => A i' j) i

/-- `[A, 0]`. -/
def appCol {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) : Matrix (Fin m) (Fin (k + 1)) ℂ :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => ℂ) 0 (fun j' => A i j') j

section App

variable {m k l : ℕ}

@[simp] theorem appRow_last (A : Matrix (Fin m) (Fin k) ℂ) (j : Fin k) : appRow A (Fin.last m) j = 0 := by
  simp [appRow]
@[simp] theorem appRow_castSucc (A : Matrix (Fin m) (Fin k) ℂ) (i : Fin m) (j : Fin k) :
    appRow A i.castSucc j = A i j := by simp [appRow]
@[simp] theorem appCol_last (A : Matrix (Fin m) (Fin k) ℂ) (i : Fin m) : appCol A i (Fin.last k) = 0 := by
  simp [appCol]
@[simp] theorem appCol_castSucc (A : Matrix (Fin m) (Fin k) ℂ) (i : Fin m) (j : Fin k) :
    appCol A i j.castSucc = A i j := by simp [appCol]

theorem appRow_conjTranspose (A : Matrix (Fin m) (Fin k) ℂ) : (appRow A)ᴴ = appCol Aᴴ := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

theorem appRow_mul (A : Matrix (Fin m) (Fin k) ℂ) (B : Matrix (Fin k) (Fin l) ℂ) :
    appRow A * B = appRow (A * B) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Matrix.mul_apply]

theorem mul_appCol (A : Matrix (Fin m) (Fin k) ℂ) (B : Matrix (Fin k) (Fin l) ℂ) :
    A * appCol B = appCol (A * B) := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [Matrix.mul_apply]

theorem appCol_mul_appRow (A : Matrix (Fin m) (Fin k) ℂ) (B : Matrix (Fin k) (Fin l) ℂ) :
    appCol A * appRow B = A * B := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

theorem trace_appRow_appCol (A : Matrix (Fin k) (Fin k) ℂ) : (appRow (appCol A)).trace = A.trace := by
  simp [Matrix.trace, Fin.sum_univ_castSucc]

theorem continuous_appRow : Continuous (appRow : Matrix (Fin m) (Fin k) ℂ → _) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa [appRow] using (continuous_const : Continuous fun _ : Matrix (Fin m) (Fin k) ℂ => (0 : ℂ))
  · simpa [appRow] using (continuous_id.matrix_elem i j)

theorem continuous_appCol : Continuous (appCol : Matrix (Fin m) (Fin k) ℂ → _) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa [appCol] using (continuous_const : Continuous fun _ : Matrix (Fin m) (Fin k) ℂ => (0 : ℂ))
  · simpa [appCol] using (continuous_id.matrix_elem i j)

theorem appCol_conjTranspose (A : Matrix (Fin m) (Fin k) ℂ) : (appCol A)ᴴ = appRow Aᴴ := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem appRow_appCol (A : Matrix (Fin m) (Fin k) ℂ) : appRow (appCol A) = appCol (appRow A) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

end App

/-! ### The maps on frames and projections -/

theorem sF_mem {V : Matrix (Fin N) (Fin n) ℂ} (hV : V ∈ Frame n N) : pre V ∈ Frame (n + 1) (N + 1) := by
  change (pre V)ᴴ * pre V = 1
  rw [pre_conjTranspose, pre_mul, show Vᴴ * V = 1 from hV, pre_one]

theorem aF_mem {V : Matrix (Fin N) (Fin n) ℂ} (hV : V ∈ Frame n N) : appRow V ∈ Frame n (N + 1) := by
  change (appRow V)ᴴ * appRow V = 1
  rw [appRow_conjTranspose, appCol_mul_appRow]
  exact hV

theorem sG_mem {P : Matrix (Fin N) (Fin N) ℂ} (hP : P ∈ Grass n N) : pre P ∈ Grass (n + 1) (N + 1) := by
  have hpp : P * P = P := hP.1.isIdempotentElem.eq
  have hps : Pᴴ = P := by rw [← star_eq_conjTranspose]; exact hP.1.isSelfAdjoint.star_eq
  have hproj : IsStarProjection (pre P) := isStarProjection_iff'.mpr
    ⟨by rw [pre_mul, hpp], by rw [star_eq_conjTranspose, pre_conjTranspose, hps]⟩
  refine ⟨hproj, ?_⟩
  rw [rank_eq_of_trace hP.1.isIdempotentElem hproj.isIdempotentElem 1 (by rw [trace_pre, Nat.cast_one]), hP.2]

theorem aG_mem {P : Matrix (Fin N) (Fin N) ℂ} (hP : P ∈ Grass n N) : appRow (appCol P) ∈ Grass n (N + 1) := by
  have hpp : P * P = P := hP.1.isIdempotentElem.eq
  have hps : Pᴴ = P := by rw [← star_eq_conjTranspose]; exact hP.1.isSelfAdjoint.star_eq
  have hproj : IsStarProjection (appRow (appCol P)) := isStarProjection_iff'.mpr
    ⟨by rw [appRow_mul, appCol_mul_appRow, mul_appCol, hpp],
     by rw [star_eq_conjTranspose, appRow_conjTranspose, appCol_conjTranspose, hps, appRow_appCol]⟩
  refine ⟨hproj, ?_⟩
  rw [rank_eq_of_trace hP.1.isIdempotentElem hproj.isIdempotentElem 0
    (by rw [trace_appRow_appCol, Nat.cast_zero, add_zero]), hP.2, add_zero]

/-- **The prepend-unit stabilization of frames** `sF V = diag(1, V)`. -/
def sF (V : Frame n N) : Frame (n + 1) (N + 1) := ⟨pre V.1, sF_mem V.2⟩

/-- **The ambient map of frames** `aF V = [V; 0]`. -/
def aF (V : Frame n N) : Frame n (N + 1) := ⟨appRow V.1, aF_mem V.2⟩

/-- **The prepend-unit stabilization of projections** `sG P = diag(1, P)`. -/
def sG (P : Grass n N) : Grass (n + 1) (N + 1) := ⟨pre P.1, sG_mem P.2⟩

/-- **The ambient map of projections** `aG P = diag(P, 0)`. -/
def aG (P : Grass n N) : Grass n (N + 1) := ⟨appRow (appCol P.1), aG_mem P.2⟩

theorem continuous_sF : Continuous (sF : Frame n N → _) :=
  (continuous_pre.comp continuous_subtype_val).subtype_mk _
theorem continuous_aF : Continuous (aF : Frame n N → _) :=
  (continuous_appRow.comp continuous_subtype_val).subtype_mk _
theorem continuous_sG : Continuous (sG : Grass n N → _) :=
  (continuous_pre.comp continuous_subtype_val).subtype_mk _
theorem continuous_aG : Continuous (aG : Grass n N → _) :=
  ((continuous_appRow.comp continuous_appCol).comp continuous_subtype_val).subtype_mk _

/-- **Strict square** `q ∘ sF = sG ∘ q`. -/
theorem q_sF (V : Frame n N) : q (sF V) = sG (q V) := by
  apply Subtype.ext
  change pre V.1 * (pre V.1)ᴴ = pre (V.1 * V.1ᴴ)
  rw [pre_conjTranspose, pre_mul]

/-- **Strict square** `q ∘ aF = aG ∘ q`. -/
theorem q_aF (V : Frame n N) : q (aF V) = aG (q V) := by
  apply Subtype.ext
  change appRow V.1 * (appRow V.1)ᴴ = appRow (appCol (V.1 * V.1ᴴ))
  rw [appRow_conjTranspose, appRow_mul, mul_appCol]

/-! ### The unitary stabilization is the block embedding at `i₀ = 0` -/

/-- `Fin n ≃ Kap 0`, `j ↦ j + 1`. -/
def kap0 (n : ℕ) : Fin n ≃ Kap (0 : Fin (n + 1)) where
  toFun j := ⟨j.succ, Fin.succ_ne_zero j⟩
  invFun a := a.1.pred a.2
  left_inv j := Fin.pred_succ j
  right_inv a := Subtype.ext (Fin.succ_pred a.1 a.2)

/-- **The unitary prepend-unit stabilization** `u ↦ diag(1, u)`, defined as the block embedding
`extU 0` after the reindexing `Fin n ≃ Kap 0`. -/
def sU (n : ℕ) : UG (Fin n) →* UG (Fin (n + 1)) := (extU (0 : Fin (n + 1))).comp (reU (kap0 n))

theorem sU_coe (u : UG (Fin n)) : (sU n u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = pre (u : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [sU, extU_coe, extMat, reU_coe, kap0, Fin.succ_ne_zero]

theorem continuous_sU (n : ℕ) : Continuous (sU n) := (continuous_extU _).comp (continuous_reU _)

/-- **Equivariance of the stabilization** `sF (V u) = sF V · diag(1, u)`. -/
theorem sF_act (V : Frame n N) (u : UG (Fin n)) : sF (act V u) = act (sF V) (sU n u) := by
  apply Subtype.ext
  change pre (V.1 * (u : Matrix (Fin n) (Fin n) ℂ)) = pre V.1 * (sU n u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  rw [sU_coe, pre_mul]

/-! ### Ordered block sums -/

/-- **The ordered block sum** `diag(A, B)`, the block matrix `fromBlocks A 0 0 B` transported by
`finSumFinEquiv`. -/
def bsum {a b c d : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) (B : Matrix (Fin c) (Fin d) ℂ) :
    Matrix (Fin (a + c)) (Fin (b + d)) ℂ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

section BSum

variable {a b c d e f : ℕ}

@[simp] theorem bsum_cc (A : Matrix (Fin a) (Fin b) ℂ) (B : Matrix (Fin c) (Fin d) ℂ) (i : Fin a) (j : Fin b) :
    bsum A B (Fin.castAdd c i) (Fin.castAdd d j) = A i j := by simp [bsum]
@[simp] theorem bsum_cn (A : Matrix (Fin a) (Fin b) ℂ) (B : Matrix (Fin c) (Fin d) ℂ) (i : Fin a) (j : Fin d) :
    bsum A B (Fin.castAdd c i) (Fin.natAdd b j) = 0 := by simp [bsum]
@[simp] theorem bsum_nc (A : Matrix (Fin a) (Fin b) ℂ) (B : Matrix (Fin c) (Fin d) ℂ) (i : Fin c) (j : Fin b) :
    bsum A B (Fin.natAdd a i) (Fin.castAdd d j) = 0 := by simp [bsum]
@[simp] theorem bsum_nn (A : Matrix (Fin a) (Fin b) ℂ) (B : Matrix (Fin c) (Fin d) ℂ) (i : Fin c) (j : Fin d) :
    bsum A B (Fin.natAdd a i) (Fin.natAdd b j) = B i j := by simp [bsum]

theorem bsum_mul (A : Matrix (Fin a) (Fin b) ℂ) (B : Matrix (Fin c) (Fin d) ℂ) (C : Matrix (Fin b) (Fin e) ℂ)
    (D : Matrix (Fin d) (Fin f) ℂ) : bsum A B * bsum C D = bsum (A * C) (B * D) := by
  simp only [bsum, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]

theorem bsum_conjTranspose (A : Matrix (Fin a) (Fin b) ℂ) (B : Matrix (Fin c) (Fin d) ℂ) :
    (bsum A B)ᴴ = bsum Aᴴ Bᴴ := by
  simp only [bsum, conjTranspose_reindex, fromBlocks_conjTranspose, conjTranspose_zero]

theorem trace_bsum (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin c) (Fin c) ℂ) :
    (bsum A B).trace = A.trace + B.trace := by
  simp [Matrix.trace, Fin.sum_univ_add]

theorem continuous_bsum : Continuous fun p : Matrix (Fin a) (Fin b) ℂ × Matrix (Fin c) (Fin d) ℂ => bsum p.1 p.2 :=
  (continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd).matrix_reindex _ _

end BSum

theorem gsum_mem {m M : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} {Q : Matrix (Fin M) (Fin M) ℂ} (hP : P ∈ Grass n N)
    (hQ : Q ∈ Grass m M) : bsum P Q ∈ Grass (n + m) (N + M) := by
  have hps : Pᴴ = P := by rw [← star_eq_conjTranspose]; exact hP.1.isSelfAdjoint.star_eq
  have hqs : Qᴴ = Q := by rw [← star_eq_conjTranspose]; exact hQ.1.isSelfAdjoint.star_eq
  have hproj : IsStarProjection (bsum P Q) := isStarProjection_iff'.mpr
    ⟨by rw [bsum_mul, hP.1.isIdempotentElem.eq, hQ.1.isIdempotentElem.eq],
     by rw [star_eq_conjTranspose, bsum_conjTranspose, hps, hqs]⟩
  refine ⟨hproj, ?_⟩
  have h := rank_eq_of_trace hP.1.isIdempotentElem hproj.isIdempotentElem Q.rank
    (by rw [trace_bsum, rank_eq_trace hQ.1.isIdempotentElem])
  rw [h, hP.2, hQ.2]

/-- **The block sum of projections** `P ⊕ Q`. -/
def gsum {m M : ℕ} (P : Grass n N) (Q : Grass m M) : Grass (n + m) (N + M) := ⟨bsum P.1 Q.1, gsum_mem P.2 Q.2⟩

theorem continuous_gsum {m M : ℕ} : Continuous fun p : Grass n N × Grass m M => gsum p.1 p.2 :=
  (continuous_bsum.comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _

/-! ### Stabilization as a block sum, and the append-unit comparison -/

/-! ### Permutation equations for block sums -/

end StableAdams.ConnectiveComplexKTheory.KGeom
