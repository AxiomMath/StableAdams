module

public import StableAdams.Topology.Grassmannian.Infinite
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Grassmannian.FrameBundle
import StableAdams.Topology.Grassmannian.DirectSum.Interleaved
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The tensor product on the infinite Grassmannians

The coordinates of `ℂ^∞ ⊗ ℂ^∞` are indexed by `ℕ × ℕ`, coded by `Nat.pair`. For infinite matrices `z, w`,
`tensZ z w (pair x y) (pair x' y') = z x x' · w y y'` (the Kronecker product). Then:

* `codeT`, `encT`: the coordinate embedding `Fin K × Fin K ↪ Fin (K·K)` and its `0/1` isometry matrix;
* **`padM_tensStage`**: on padded stages `tensZ` is the padded matrix `E (P ⊗ Q) Eᴴ`;
* **`tensStage_mem`**: it is a rank-`a·b` projection (the Kronecker product of frames is a frame);
* **`tensG : G∞(a) → G∞(b) → G∞(a·b)`**, `tensG_stg`, and continuity on every compact family
  (`continuous_tensG_compact`, from common-stage lifts `exists_commonG`).
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom
open scoped Kronecker

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

/-- **The tensor product of infinite matrices**, in the coordinates `Nat.pair`. -/
def tensZ (z w : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  z (Nat.unpair i).1 (Nat.unpair j).1 * w (Nat.unpair i).2 (Nat.unpair j).2

theorem pair_lt_sq {K x y : ℕ} (hx : x < K) (hy : y < K) : Nat.pair x y < K * K := by
  have h := Nat.pair_lt_max_add_one_sq x y
  have : max x y + 1 ≤ K := by omega
  calc Nat.pair x y < (max x y + 1) ^ 2 := h
    _ ≤ K ^ 2 := Nat.pow_le_pow_left this 2
    _ = K * K := by ring

variable {K : ℕ}

/-- The code of a pair of stage coordinates. -/
def codeT (p : Fin K × Fin K) : Fin (K * K) := ⟨Nat.pair p.1 p.2, pair_lt_sq p.1.2 p.2.2⟩

theorem codeT_injective : Injective (codeT : Fin K × Fin K → Fin (K * K)) := fun p p' h => by
  have h1 := congrArg Nat.unpair (congrArg Fin.val h)
  simp only [codeT, Nat.unpair_pair, Prod.mk.injEq] at h1
  exact Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)

/-- The `0/1` isometry matrix of the coordinate embedding. -/
def encT (K : ℕ) : Matrix (Fin (K * K)) (Fin K × Fin K) ℂ := fun i p => if codeT p = i then 1 else 0

theorem encT_isometry (K : ℕ) : (encT K)ᴴ * encT K = 1 := by
  ext s t
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, encT]
  rw [Finset.sum_eq_single (codeT s)]
  · by_cases h : s = t
    · subst h; simp
    · have h' : codeT t ≠ codeT s := fun e => h (codeT_injective e).symm
      simp [h, h']
  · intro i _ hi; simp [Ne.symm hi]
  · simp

/-- The stage matrix `E (P ⊗ Q) Eᴴ`. -/
def tensStageM (P Q : Matrix (Fin K) (Fin K) ℂ) : Matrix (Fin (K * K)) (Fin (K * K)) ℂ :=
  encT K * (P ⊗ₖ Q) * (encT K)ᴴ

theorem tensStageM_apply_code (P Q : Matrix (Fin K) (Fin K) ℂ) (p p' : Fin K × Fin K) :
    tensStageM P Q (codeT p) (codeT p') = P p.1 p'.1 * Q p.2 p'.2 := by
  unfold tensStageM
  rw [Matrix.mul_apply, Finset.sum_eq_single p']
  · rw [Matrix.mul_apply, Finset.sum_eq_single p]
    · simp [encT, kroneckerMap_apply]
    · intro u _ hu; simp [encT, codeT_injective.ne hu]
    · simp
  · intro u _ hu; simp [encT, conjTranspose_apply, codeT_injective.ne hu]
  · simp

theorem tensStageM_apply_left (P Q : Matrix (Fin K) (Fin K) ℂ) (i j : Fin (K * K))
    (hi : ∀ p : Fin K × Fin K, codeT p ≠ i) : tensStageM P Q i j = 0 := by
  unfold tensStageM
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_zero fun u _ => by simp [encT, hi u], zero_mul]

theorem tensStageM_apply_right (P Q : Matrix (Fin K) (Fin K) ℂ) (i j : Fin (K * K))
    (hj : ∀ p : Fin K × Fin K, codeT p ≠ j) : tensStageM P Q i j = 0 := by
  unfold tensStageM
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun t _ => by simp [encT, conjTranspose_apply, hj t]

/-- A coordinate is a stage code iff both of its components are below the stage. -/
theorem code_of_lt {i : ℕ} (h : (Nat.unpair i).1 < K ∧ (Nat.unpair i).2 < K) :
    ∃ hi : i < K * K, codeT (⟨(Nat.unpair i).1, h.1⟩, ⟨(Nat.unpair i).2, h.2⟩) = ⟨i, hi⟩ :=
  ⟨by have := pair_lt_sq h.1 h.2; rwa [Nat.pair_unpair] at this,
    Fin.ext (Nat.pair_unpair i)⟩

theorem not_code {i : ℕ} (h : ¬ ((Nat.unpair i).1 < K ∧ (Nat.unpair i).2 < K)) (p : Fin K × Fin K) :
    (codeT p).1 ≠ i := fun e => by
  apply h
  rw [← e]
  simp [codeT, Nat.unpair_pair]

theorem padG_zero_of_left {a : ℕ} (P : Grass a K) {x : ℕ} (hx : K ≤ x) (y : ℕ) : padG a K P x y = 0 := by
  unfold padG; split_ifs <;> first | rfl | omega

theorem padG_zero_of_right {a : ℕ} (P : Grass a K) (x : ℕ) {y : ℕ} (hy : K ≤ y) : padG a K P x y = 0 := by
  unfold padG; split_ifs <;> first | rfl | omega

theorem tensZ_zero_of_not {a b : ℕ} (P : Grass a K) (Q : Grass b K) {i : ℕ}
    (h : ¬ ((Nat.unpair i).1 < K ∧ (Nat.unpair i).2 < K)) (j : ℕ) :
    tensZ (padG a K P) (padG b K Q) i j = 0 := by
  unfold tensZ
  rcases not_and_or.1 h with h1 | h1
  · rw [padG_zero_of_left P (by omega), zero_mul]
  · rw [padG_zero_of_left Q (by omega), mul_zero]

theorem tensZ_zero_of_not' {a b : ℕ} (P : Grass a K) (Q : Grass b K) (i : ℕ) {j : ℕ}
    (h : ¬ ((Nat.unpair j).1 < K ∧ (Nat.unpair j).2 < K)) :
    tensZ (padG a K P) (padG b K Q) i j = 0 := by
  unfold tensZ
  rcases not_and_or.1 h with h1 | h1
  · rw [padG_zero_of_right P _ (by omega), zero_mul]
  · rw [padG_zero_of_right Q _ (by omega), mul_zero]

/-- **On padded stages, `tensZ` is the padded stage matrix `E (P ⊗ Q) Eᴴ`.** -/
theorem padM_tensStage {a b : ℕ} (P : Grass a K) (Q : Grass b K) (i j : ℕ) :
    tensZ (padG a K P) (padG b K Q) i j =
      if h : i < K * K then (if h' : j < K * K then tensStageM P.1 Q.1 ⟨i, h⟩ ⟨j, h'⟩ else 0) else 0 := by
  by_cases hi : (Nat.unpair i).1 < K ∧ (Nat.unpair i).2 < K
  · obtain ⟨hilt, hic⟩ := code_of_lt hi
    by_cases hj : (Nat.unpair j).1 < K ∧ (Nat.unpair j).2 < K
    · obtain ⟨hjlt, hjc⟩ := code_of_lt hj
      rw [dite_eq_left hilt, dite_eq_left hjlt, ← hic, ← hjc, tensStageM_apply_code]
      simp [tensZ, padG, hi.1, hi.2, hj.1, hj.2]
    · rw [tensZ_zero_of_not' P Q i hj, dite_eq_left hilt]
      split_ifs with hjlt
      · exact (tensStageM_apply_right P.1 Q.1 _ _ fun p hp => not_code hj p (congrArg Fin.val hp)).symm
      · rfl
  · rw [tensZ_zero_of_not P Q hi j]
    split_ifs with hilt hjlt
    · exact (tensStageM_apply_left P.1 Q.1 _ _ fun p hp => not_code hi p (congrArg Fin.val hp)).symm
    · rfl
    · rfl

/-- **The Kronecker product of two projections, at a common stage, is a rank-`a·b` projection.** -/
theorem tensStage_mem {a b : ℕ} (P : Grass a K) (Q : Grass b K) :
    tensStageM P.1 Q.1 ∈ Grass (a * b) (K * K) := by
  obtain ⟨V, hV⟩ := q_surjective P
  obtain ⟨W, hW⟩ := q_surjective Q
  let T' : Matrix (Fin (K * K)) (Fin a × Fin b) ℂ := encT K * (V.1 ⊗ₖ W.1)
  let T : Matrix (Fin (K * K)) (Fin (a * b)) ℂ := T'.submatrix id finProdFinEquiv.symm
  have hVW : (V.1 ⊗ₖ W.1)ᴴ * (V.1 ⊗ₖ W.1) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, show V.1ᴴ * V.1 = 1 from V.2,
      show W.1ᴴ * W.1 = 1 from W.2, one_kronecker_one]
  have hT' : T'ᴴ * T' = 1 := by
    change (encT K * (V.1 ⊗ₖ W.1))ᴴ * (encT K * (V.1 ⊗ₖ W.1)) = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (encT K)ᴴ, encT_isometry, Matrix.one_mul, hVW]
  have hTf : T ∈ Frame (a * b) (K * K) := by
    change (T'.submatrix id finProdFinEquiv.symm)ᴴ * T'.submatrix id finProdFinEquiv.symm = 1
    rw [conjTranspose_submatrix]
    exact (submatrix_mul_equiv T'ᴴ T' finProdFinEquiv.symm (Equiv.refl _) finProdFinEquiv.symm).trans
      (by rw [hT', submatrix_one_equiv])
  have hq : qMat T = tensStageM P.1 Q.1 := by
    change T'.submatrix id finProdFinEquiv.symm * (T'.submatrix id finProdFinEquiv.symm)ᴴ = _
    rw [conjTranspose_submatrix, show T'.submatrix id finProdFinEquiv.symm * T'ᴴ.submatrix finProdFinEquiv.symm id =
      T' * T'ᴴ from (submatrix_mul_equiv T' T'ᴴ id finProdFinEquiv.symm id).trans (submatrix_id_id _)]
    change (encT K * (V.1 ⊗ₖ W.1)) * (encT K * (V.1 ⊗ₖ W.1))ᴴ = encT K * (P.1 ⊗ₖ Q.1) * (encT K)ᴴ
    rw [← hV, ← hW]
    change _ = encT K * ((V.1 * V.1ᴴ) ⊗ₖ (W.1 * W.1ᴴ)) * (encT K)ᴴ
    rw [mul_kronecker_mul, ← conjTranspose_kronecker, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [← hq]
  exact qMat_mem hTf

/-- **The tensor product on a common finite stage.** -/
def tensGrass {a b : ℕ} (P : Grass a K) (Q : Grass b K) : Grass (a * b) (K * K) :=
  ⟨tensStageM P.1 Q.1, tensStage_mem P Q⟩

theorem continuous_kron {m n : Type} :
    Continuous fun p : Matrix m m ℂ × Matrix n n ℂ => p.1 ⊗ₖ p.2 :=
  continuous_pi fun i => continuous_pi fun j =>
    ((continuous_fst.matrix_elem i.1 j.1).mul (continuous_snd.matrix_elem i.2 j.2))

theorem continuous_tensGrass {a b : ℕ} :
    Continuous fun p : Grass a K × Grass b K => tensGrass p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have hk : Continuous fun p : Grass a K × Grass b K => p.1.1 ⊗ₖ p.2.1 :=
    continuous_kron.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  exact (continuous_const.matrix_mul hk).matrix_mul continuous_const

theorem padG_tensGrass {a b : ℕ} (P : Grass a K) (Q : Grass b K) :
    padG (a * b) (K * K) (tensGrass P Q) = tensZ (padG a K P) (padG b K Q) := by
  funext i j; rw [padM_tensStage]; rfl

/-! ### The infinite Grassmannian -/

/-- **The tensor product `G∞(a) × G∞(b) → G∞(a·b)`.** -/
def tensG {a b : ℕ} (P : Ginf a) (Q : Ginf b) : Ginf (a * b) :=
  ⟨tensZ P.1 Q.1, by
    obtain ⟨K, g, g', hg, hg'⟩ := exists_commonG (X := PUnit) (ContinuousMap.const _ P) (ContinuousMap.const _ Q)
    refine ⟨K * K, tensGrass (g PUnit.unit) (g' PUnit.unit), ?_⟩
    rw [padG_tensGrass]
    exact congrArg₂ tensZ (congrArg Subtype.val (hg PUnit.unit)) (congrArg Subtype.val (hg' PUnit.unit))⟩

@[simp] theorem tensG_val {a b : ℕ} (P : Ginf a) (Q : Ginf b) : (tensG P Q).1 = tensZ P.1 Q.1 := rfl

theorem tensG_stg {a b : ℕ} (P : Grass a K) (Q : Grass b K) :
    tensG (stgG a K P) (stgG b K Q) = stgG (a * b) (K * K) (tensGrass P Q) :=
  Subtype.ext (padG_tensGrass P Q).symm

/-- **Continuity of the tensor product on compact families.** -/
theorem continuous_tensG_compact {X : Type} [TopologicalSpace X] [CompactSpace X] {a b : ℕ}
    (L : C(X, Ginf a)) (L' : C(X, Ginf b)) : Continuous fun t => tensG (L t) (L' t) := by
  obtain ⟨K, g, g', hg, hg'⟩ := exists_commonG L L'
  have h1 : Continuous fun t => (g t, g' t) := (g.prodMk g').continuous
  have hc : Continuous ((fun p : Grass a K × Grass b K => tensGrass p.1 p.2) ∘ fun t => (g t, g' t)) :=
    Continuous.comp (continuous_tensGrass (K := K) (a := a) (b := b)) h1
  have hs := (Union.continuous_stg (X := fun N => ↥(Grass (a * b) N)) (padG (a * b)) (K * K)).comp hc
  refine hs.congr fun t => ?_
  change stgG (a * b) (K * K) (tensGrass (g t) (g' t)) = _
  rw [← tensG_stg, hg t, hg' t]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
