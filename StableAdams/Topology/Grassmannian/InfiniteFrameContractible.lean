module

public import StableAdams.Topology.Grassmannian.Infinite
public import StableAdams.Topology.Grassmannian.PaddedUnionLift
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `F∞(n)` is contractible

An actual contraction, compatible with every finite stage:

* `shFun`: the shift `V ↦ [0_n; V]` of padded frames (rows move down by `n`); `shInf : F∞(n) → F∞(n)`;
* `linFun s f = (1 - s) f + s · shFun f`; its stage matrix `linMat s W` (in `F(n, n + N)`) is injective for every
  real `s` (`linMat_injective`: compare the row `n + k` at the last nonzero coordinate `k` of `W w`), so its Gram
  matrix is positive definite;
* `H1 s W = linMat s W · (√Gram)⁻¹` (the orthonormalization by the positive square root, `normFrame_mem`,
  continuous by `continuous_normalize`), compatible with the ambient maps (`H1_aF`), giving the homotopy
  `homotopyShift : id ≃ shInf` on `F∞(n)`;
* `Kfun t f = cos(πt/2) shFun f + sin(πt/2) e`, `e` the standard frame of the first `n` coordinates (orthogonal to
  every shifted frame), giving `homotopyBase : shInf ≃ const e∞`;
* **`contractibleSpace_Finf`**: `F∞(n)` is contractible.
-/

noncomputable section

open Matrix Set Function Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n N : ℕ}

/-! ### Padded functions as matrices -/

/-- The first `M` rows of a padded function. -/
def toMat (M : ℕ) (f : ℕ → Fin n → ℂ) : Matrix (Fin M) (Fin n) ℂ := Matrix.of fun i a => f i.1 a

@[simp] theorem toMat_apply (M : ℕ) (f : ℕ → Fin n → ℂ) (i : Fin M) (a : Fin n) : toMat M f i a = f i.1 a := rfl

/-- `f` vanishes from row `K` on. -/
def Supp (f : ℕ → Fin n → ℂ) (K : ℕ) : Prop := ∀ i, K ≤ i → ∀ a, f i a = 0

theorem toMat_succ (M : ℕ) (f : ℕ → Fin n → ℂ) (h : ∀ a, f M a = 0) : toMat (M + 1) f = appRow (toMat M f) := by
  ext i a
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [h]
  · simp

theorem gram_appRow {M : ℕ} (A : Matrix (Fin M) (Fin n) ℂ) : (appRow A)ᴴ * appRow A = Aᴴ * A := by
  rw [appRow_conjTranspose, appCol_mul_appRow]

theorem gram_toMat_add (f : ℕ → Fin n → ℂ) {K : ℕ} (hf : Supp f K) :
    ∀ k, (toMat (K + k) f)ᴴ * toMat (K + k) f = (toMat K f)ᴴ * toMat K f
  | 0 => rfl
  | k + 1 => by
    rw [show K + (k + 1) = (K + k) + 1 from rfl, toMat_succ _ f (hf (K + k) (by omega)), gram_appRow,
      gram_toMat_add f hf k]

theorem gram_toMat_le (f : ℕ → Fin n → ℂ) {K M : ℕ} (hf : Supp f K) (hM : K ≤ M) :
    (toMat M f)ᴴ * toMat M f = (toMat K f)ᴴ * toMat K f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  exact gram_toMat_add f hf k

theorem supp_padF (W : Frame n N) : Supp (padF n N W) N := fun i hi a => by
  simp [padF, show ¬ i < N by omega]

theorem toMat_padF (W : Frame n N) : toMat N (padF n N W) = W.1 := by
  ext i a; simp [padF, i.2]

theorem gram_padF {M : ℕ} (W : Frame n N) (hM : N ≤ M) : (toMat M (padF n N W))ᴴ * toMat M (padF n N W) = 1 := by
  rw [gram_toMat_le _ (supp_padF W) hM, toMat_padF]; exact W.2

/-- The padding of a frame whose matrix is the first rows of a padded function is that function. -/
theorem padF_eq_of_toMat {M : ℕ} (V : Frame n M) (f : ℕ → Fin n → ℂ) (hf : Supp f M) (hV : V.1 = toMat M f) :
    padF n M V = f := by
  funext i a
  by_cases hi : i < M
  · simp only [padF, hi, ↓reduceDIte, hV, toMat_apply]
  · simp only [padF, hi, ↓reduceDIte]; exact (hf i (by omega) a).symm

/-! ### Orthonormalization by the positive square root of the Gram matrix -/

theorem normFrame_mem {M : ℕ} (A : Matrix (Fin M) (Fin n) ℂ) (hA : (Aᴴ * A).PosDef) :
    A * (CFC.sqrt (Aᴴ * A))⁻¹ ∈ Frame n M := by
  let G : Matrix (Fin n) (Fin n) ℂ := Aᴴ * A
  let S : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt G
  have hG0 : 0 ≤ G := hA.posSemidef.nonneg
  have hSunit : IsUnit S := (CFC.isUnit_sqrt_iff G hG0).2 hA.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hSunit
  have hSL : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have hSR : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet
  have hSstar : Sᴴ = S := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg G)).isHermitian.eq
  have hSinvstar : (S⁻¹)ᴴ = S⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hSstar]
  have hSsq : S * S = G := by simpa only [pow_two] using CFC.sq_sqrt G hG0
  change (A * S⁻¹)ᴴ * (A * S⁻¹) = 1
  calc (A * S⁻¹)ᴴ * (A * S⁻¹) = S⁻¹ * (Aᴴ * A) * S⁻¹ := by
        simp only [Matrix.conjTranspose_mul, hSinvstar, Matrix.mul_assoc]
    _ = (S⁻¹ * S) * (S * S⁻¹) := by
        rw [show Aᴴ * A = S * S from hSsq.symm]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hSL, hSR, Matrix.mul_one]

theorem normalize_of_gram_one {M : ℕ} (A : Matrix (Fin M) (Fin n) ℂ) (h : Aᴴ * A = 1) :
    A * (CFC.sqrt (Aᴴ * A))⁻¹ = A := by
  rw [h, CFC.sqrt_one, inv_one, Matrix.mul_one]

theorem continuous_normalize {X : Type*} [TopologicalSpace X] {M : ℕ} (A : X → Matrix (Fin M) (Fin n) ℂ)
    (hA : Continuous A) (hpd : ∀ x, ((A x)ᴴ * A x).PosDef) :
    Continuous fun x => A x * (CFC.sqrt ((A x)ᴴ * A x))⁻¹ := by
  have hG : Continuous fun x => (A x)ᴴ * A x := hA.matrix_conjTranspose.matrix_mul hA
  have hS : Continuous fun x => CFC.sqrt ((A x)ᴴ * A x) :=
    (CFC.continuousOn_sqrt (A := Matrix (Fin n) (Fin n) ℂ)).comp_continuous hG
      (fun x => (Matrix.posSemidef_conjTranspose_mul_self (A x)).nonneg)
  have hSinv : Continuous fun x => (CFC.sqrt ((A x)ᴴ * A x))⁻¹ := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hSdet : IsUnit (CFC.sqrt ((A x)ᴴ * A x)).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 ((CFC.isUnit_sqrt_iff _ (hpd x).posSemidef.nonneg).2 (hpd x).isUnit)
    have hInvAt : ContinuousAt (fun B : Matrix (Fin n) (Fin n) ℂ => B⁻¹) (CFC.sqrt ((A x)ᴴ * A x)) :=
      continuousAt_matrix_inv _ (by
        simpa only [Ring.inverse_eq_inv'] using NormedField.continuousAt_inv.mpr (isUnit_iff_ne_zero.mp hSdet))
    exact ContinuousAt.comp (g := fun B : Matrix (Fin n) (Fin n) ℂ => B⁻¹) hInvAt hS.continuousAt
  exact hA.matrix_mul hSinv

/-! ### The shift -/

/-- The shift of padded frames by `n` rows. -/
def shFun (f : ℕ → Fin n → ℂ) : ℕ → Fin n → ℂ := fun i a => if n ≤ i then f (i - n) a else 0

theorem supp_shFun {f : ℕ → Fin n → ℂ} {K : ℕ} (hf : Supp f K) : Supp (shFun f) (n + K) := fun i hi a => by
  simp only [shFun]
  split_ifs
  · exact hf _ (by omega) a
  · rfl

theorem gram_shFun (f : ℕ → Fin n → ℂ) (K : ℕ) :
    (toMat (n + K) (shFun f))ᴴ * toMat (n + K) (shFun f) = (toMat K f)ᴴ * toMat K f := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, toMat_apply, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd]
  have h1 : ∀ i : Fin n, star (shFun f i.1 a) * shFun f i.1 b = 0 := fun i => by
    simp [shFun, show ¬ n ≤ i.1 from not_le.2 i.2]
  have h2 : ∀ j : Fin K, star (shFun f (n + j.1) a) * shFun f (n + j.1) b = star (f j.1 a) * f j.1 b := fun j => by
    simp [shFun]
  simp only [h1, h2, Finset.sum_const_zero, zero_add]

theorem shFrame_mem (W : Frame n N) : toMat (n + N) (shFun (padF n N W)) ∈ Frame n (n + N) := by
  change _ = _
  rw [gram_shFun, toMat_padF]; exact W.2

/-- The shifted stage frame `[0_n; W]`. -/
def shFr (W : Frame n N) : Frame n (n + N) := ⟨_, shFrame_mem W⟩

theorem padF_shFr (W : Frame n N) : padF n (n + N) (shFr W) = shFun (padF n N W) :=
  padF_eq_of_toMat _ _ (supp_shFun (supp_padF W)) rfl

/-- **The shift `F∞(n) → F∞(n)`.** -/
def shInf (V : Finf n) : Finf n :=
  ⟨shFun V.1, by
    obtain ⟨N, W, h⟩ := V.2
    exact ⟨n + N, shFr W, by rw [padF_shFr, h]⟩⟩

theorem shInf_stg (W : Frame n N) : shInf (stgF n N W) = stgF n (n + N) (shFr W) :=
  Subtype.ext (padF_shFr W).symm

theorem continuous_shMat : Continuous fun W : Frame n N => toMat (n + N) (shFun (padF n N W)) := by
  refine continuous_matrix fun i a => ?_
  simp only [toMat_apply, shFun]
  split_ifs
  · exact (continuous_apply a).comp ((continuous_apply _).comp (continuous_padF n N))
  · exact continuous_const

theorem continuous_shInf : Continuous (shInf : Finf n → Finf n) :=
  Union.continuous_of_stg _ fun N => by
    have : shInf ∘ stgF n N = stgF n (n + N) ∘ shFr := funext shInf_stg
    rw [this]
    exact (Union.continuous_stg _ _).comp (continuous_shMat.subtype_mk _)

/-! ### The straight-line homotopy and its injectivity -/

/-- `(1 - s) f + s · shFun f`. -/
def linFun (s : ℝ) (f : ℕ → Fin n → ℂ) : ℕ → Fin n → ℂ := fun i a =>
  ((1 - s : ℝ) : ℂ) * f i a + (s : ℂ) * shFun f i a

theorem supp_linFun (s : ℝ) {f : ℕ → Fin n → ℂ} {K : ℕ} (hf : Supp f K) : Supp (linFun s f) (n + K) :=
  fun i hi a => by
    simp only [linFun, supp_shFun hf i hi a, hf i (by omega) a, mul_zero, add_zero]

/-- The stage matrix of the straight line. -/
def linMat (s : ℝ) (W : Frame n N) : Matrix (Fin (n + N)) (Fin n) ℂ := toMat (n + N) (linFun s (padF n N W))

theorem frame_injective (W : Frame n N) : Injective (W.1 *ᵥ ·) := fun v w h => by
  have := congrArg (W.1ᴴ *ᵥ ·) h
  simp only [mulVec_mulVec, show W.1ᴴ * W.1 = 1 from W.2, one_mulVec] at this
  exact this

theorem linMat_mulVec (s : ℝ) (W : Frame n N) (w : Fin n → ℂ) (i : Fin (n + N)) :
    (linMat s W *ᵥ w) i = ((1 - s : ℝ) : ℂ) * (∑ a, padF n N W i.1 a * w a) +
      (s : ℂ) * (if n ≤ i.1 then ∑ a, padF n N W (i.1 - n) a * w a else 0) := by
  by_cases h : n ≤ i.1 <;>
    simp [linMat, mulVec, dotProduct, linFun, shFun, h, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem padF_mulVec (W : Frame n N) (w : Fin n → ℂ) (j : ℕ) :
    ∑ a, padF n N W j a * w a = if h : j < N then (W.1 *ᵥ w) ⟨j, h⟩ else 0 := by
  by_cases h : j < N
  · simp [padF, h, mulVec, dotProduct]
  · simp [padF, h]

/-- **The straight line has injective stage matrices.** -/
theorem linMat_injective (s : ℝ) (W : Frame n N) : Injective (linMat s W *ᵥ ·) := by
  have hker : ∀ w, linMat s W *ᵥ w = 0 → w = 0 := by
    intro w hw
    by_contra hw0
    have hx : W.1 *ᵥ w ≠ 0 := fun h0 => hw0 (frame_injective W (show W.1 *ᵥ w = W.1 *ᵥ 0 by rw [h0, mulVec_zero]))
    set x := W.1 *ᵥ w
    have hne : (Finset.univ.filter fun j : Fin N => x j ≠ 0).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      exact hx (funext fun j => by simpa using hemp (Finset.mem_univ j))
    set k := (Finset.univ.filter fun j : Fin N => x j ≠ 0).max' hne
    have hk : x k ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
    have hgt : ∀ j : Fin N, k < j → x j = 0 := fun j hj => by
      by_contra hxj
      exact absurd (Finset.le_max' _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxj⟩)) (not_le.2 hj)
    by_cases hs : s = 0
    · have h1 := congrFun hw ⟨k.1, by omega⟩
      rw [linMat_mulVec, hs, padF_mulVec] at h1
      simp only [k.2, ↓reduceDIte, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
        add_zero, Pi.zero_apply] at h1
      exact hk h1
    · have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; exact absurd (funext fun a => Fin.elim0 a) hw0
        · exact h0
      have h1 := congrFun hw ⟨n + k.1, by omega⟩
      rw [linMat_mulVec, padF_mulVec, padF_mulVec] at h1
      have hz : (if h : n + k.1 < N then (W.1 *ᵥ w) ⟨n + k.1, h⟩ else 0) = 0 := by
        split_ifs with h
        · exact hgt _ (Fin.lt_def.2 (by simp; omega))
        · rfl
      rw [hz] at h1
      simp only [mul_zero, zero_add, show n ≤ n + k.1 by omega, ↓reduceIte, Nat.add_sub_cancel_left, k.2,
        ↓reduceDIte, Pi.zero_apply, Fin.eta] at h1
      exact hk ((mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 hs))
  intro v w h
  have h' : linMat s W *ᵥ v = linMat s W *ᵥ w := h
  have := hker (v - w) (by rw [mulVec_sub, h', sub_self])
  exact sub_eq_zero.1 this

theorem linMat_posDef (s : ℝ) (W : Frame n N) : ((linMat s W)ᴴ * linMat s W).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self _ (linMat_injective s W)

/-- **The orthonormalized straight line** in `F(n, n + N)`. -/
def H1 (s : ℝ) (W : Frame n N) : Frame n (n + N) :=
  ⟨linMat s W * (CFC.sqrt ((linMat s W)ᴴ * linMat s W))⁻¹, normFrame_mem _ (linMat_posDef s W)⟩

theorem linMat_aF (s : ℝ) (W : Frame n N) : linMat s (aF W) = appRow (linMat s W) := by
  unfold linMat
  rw [padF_aF]
  exact toMat_succ _ _ (supp_linFun s (supp_padF W) _ le_rfl)

/-- **Compatibility with the ambient maps.** -/
theorem H1_aF (s : ℝ) (W : Frame n N) : H1 s (aF W) = aF (H1 s W) := by
  apply Subtype.ext
  change linMat s (aF W) * (CFC.sqrt ((linMat s (aF W))ᴴ * linMat s (aF W)))⁻¹ =
    appRow (linMat s W * (CFC.sqrt ((linMat s W)ᴴ * linMat s W))⁻¹)
  rw [linMat_aF, gram_appRow, appRow_mul]

theorem continuous_linMatI : Continuous fun q : I × Frame n N => linMat (q.1 : ℝ) q.2 := by
  refine continuous_matrix fun i a => ?_
  simp only [linMat, toMat_apply, linFun, shFun]
  have hp : ∀ j, Continuous fun p : I × Frame n N => padF n N p.2 j a := fun j =>
    (continuous_apply a).comp ((continuous_apply j).comp ((continuous_padF n N).comp continuous_snd))
  have hs : Continuous fun p : I × Frame n N => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  refine ((Complex.continuous_ofReal.comp (continuous_const.sub hs)).mul (hp _)).add
    ((Complex.continuous_ofReal.comp hs).mul ?_)
  split_ifs
  · exact hp _
  · exact continuous_const

theorem continuous_H1I : Continuous fun q : I × Frame n N => H1 (q.1 : ℝ) q.2 :=
  (continuous_normalize _ continuous_linMatI fun q => linMat_posDef q.1 q.2).subtype_mk _

theorem H1_zero (W : Frame n N) : padF n (n + N) (H1 0 W) = padF n N W := by
  have hlin : linFun 0 (padF n N W) = padF n N W := by funext i a; simp [linFun]
  have hmat : (H1 0 W).1 = toMat (n + N) (padF n N W) := by
    change linMat 0 W * _ = _
    rw [normalize_of_gram_one _ (by rw [linMat, hlin]; exact gram_padF W (by omega)), linMat, hlin]
  exact padF_eq_of_toMat _ _ (fun i hi => supp_padF W i (by omega)) hmat

theorem H1_one (W : Frame n N) : H1 1 W = shFr W := by
  have hlin : linFun 1 (padF n N W) = shFun (padF n N W) := by funext i a; simp [linFun]
  apply Subtype.ext
  change linMat 1 W * _ = toMat (n + N) (shFun (padF n N W))
  rw [normalize_of_gram_one _ (by rw [linMat, hlin]; exact (shFr W).2), linMat, hlin]

/-- The homotopy on `I × F∞(n)`. -/
def homShiftFun (p : I × Finf n) : Finf n :=
  Union.lift (pad := padF n) (fun N W => stgF n (n + N) (H1 (p.1 : ℝ) W)) p.2

theorem H1_compat (s : ℝ) (N : ℕ) (V : Frame n N) :
    stgF n (n + (N + 1)) (H1 s (aF V)) = stgF n (n + N) (H1 s V) := by
  rw [H1_aF]; exact stgF_aF _

theorem homShiftFun_stg (s : I) (W : Frame n N) : homShiftFun (s, stgF n N W) = stgF n (n + N) (H1 s W) :=
  Union.lift_stg (X := fun N => ↥(Frame n N)) (fun N => (aF : Frame n N → Frame n (N + 1)))
    (fun N V => padF_aF V) (padF_injective n) (fun N W => stgF n (n + N) (H1 (s : ℝ) W))
    (fun N V => H1_compat s N V) N W

theorem continuous_homShiftFun : Continuous (homShiftFun (n := n)) :=
  Union.continuous_lift₂ (X := fun N => ↥(Frame n N)) (fun N => (aF : Frame n N → Frame n (N + 1)))
    (fun N V => padF_aF V) (padF_injective n)
    (fun N (q : I × Frame n N) => stgF n (n + N) (H1 (q.1 : ℝ) q.2)) (fun N p V => H1_compat p N V)
    fun N => (Union.continuous_stg _ _).comp continuous_H1I

/-- **`id ≃ shInf` on `F∞(n)`.** -/
def homotopyShift : ContinuousMap.Homotopy (ContinuousMap.id (Finf n)) ⟨shInf, continuous_shInf⟩ where
  toFun := homShiftFun
  continuous_toFun := continuous_homShiftFun
  map_zero_left V := by
    obtain ⟨N, W, rfl⟩ := Union.exists_stg _ V
    change homShiftFun (0, stgF n N W) = stgF n N W
    rw [homShiftFun_stg]
    exact Subtype.ext (H1_zero W)
  map_one_left V := by
    obtain ⟨N, W, rfl⟩ := Union.exists_stg _ V
    change homShiftFun (1, stgF n N W) = shInf (stgF n N W)
    rw [homShiftFun_stg, shInf_stg]
    exact congrArg _ (H1_one W)

/-! ### Rotating the shifted frame onto the standard frame -/

/-- The standard frame of the first `n` coordinates. -/
def eFun (n : ℕ) : ℕ → Fin n → ℂ := fun i a => if i = a.1 then 1 else 0

theorem supp_eFun (n : ℕ) : Supp (eFun n) n := fun i hi a => by
  simp [eFun, show i ≠ a.1 by omega]

theorem toMat_eFun : toMat n (eFun n) = 1 := by
  ext i a
  simp [eFun, Matrix.one_apply, Fin.ext_iff]

theorem gram_eFun (M : ℕ) (hM : n ≤ M) : (toMat M (eFun n))ᴴ * toMat M (eFun n) = 1 := by
  rw [gram_toMat_le _ (supp_eFun n) hM, toMat_eFun, conjTranspose_one, Matrix.mul_one]

theorem sh_mul_e (f : ℕ → Fin n → ℂ) (M : ℕ) : (toMat M (shFun f))ᴴ * toMat M (eFun n) = 0 := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, toMat_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : n ≤ i.1
  · simp [eFun, show i.1 ≠ b.1 by omega]
  · simp [shFun, h]

/-- The rotation `cos(πt/2) shFun f + sin(πt/2) e`. -/
def Kfun (t : ℝ) (f : ℕ → Fin n → ℂ) : ℕ → Fin n → ℂ := fun i a =>
  (Real.cos (Real.pi / 2 * t) : ℂ) * shFun f i a + (Real.sin (Real.pi / 2 * t) : ℂ) * eFun n i a

theorem supp_Kfun (t : ℝ) {f : ℕ → Fin n → ℂ} {K : ℕ} (hf : Supp f K) : Supp (Kfun t f) (n + K) := fun i hi a => by
  simp only [Kfun, supp_shFun hf i hi a, supp_eFun n i (by omega) a, mul_zero, add_zero]

theorem toMat_Kfun (t : ℝ) (f : ℕ → Fin n → ℂ) (M : ℕ) :
    toMat M (Kfun t f) = (Real.cos (Real.pi / 2 * t) : ℂ) • toMat M (shFun f) +
      (Real.sin (Real.pi / 2 * t) : ℂ) • toMat M (eFun n) := by
  ext i a; simp [Kfun]

theorem frame_combo {M : ℕ} (S E : Matrix (Fin M) (Fin n) ℂ) (c s : ℝ) (hSS : Sᴴ * S = 1) (hEE : Eᴴ * E = 1)
    (hSE : Sᴴ * E = 0) (hcs : c ^ 2 + s ^ 2 = 1) :
    ((c : ℂ) • S + (s : ℂ) • E)ᴴ * ((c : ℂ) • S + (s : ℂ) • E) = 1 := by
  have hES : Eᴴ * S = 0 := by
    rw [← conjTranspose_conjTranspose S, ← conjTranspose_mul, hSE, conjTranspose_zero]
  have hc : star (c : ℂ) = c := Complex.conj_ofReal _
  have hs : star (s : ℂ) = s := Complex.conj_ofReal _
  have hcs' : (c : ℂ) * c + (s : ℂ) * s = 1 := by
    rw [← sq, ← sq]; exact_mod_cast hcs
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hc, hs]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, hSS, hEE, hSE,
    hES, smul_zero, add_zero, zero_add]
  rw [← add_smul, hcs', one_smul]

theorem Kframe_mem (t : ℝ) (W : Frame n N) : toMat (n + N) (Kfun t (padF n N W)) ∈ Frame n (n + N) := by
  change _ = _
  rw [toMat_Kfun]
  exact frame_combo _ _ _ _ (shFr W).2 (gram_eFun _ (by omega)) (sh_mul_e _ _) (Real.cos_sq_add_sin_sq _)

/-- The rotated stage frame. -/
def Kfr (t : ℝ) (W : Frame n N) : Frame n (n + N) := ⟨_, Kframe_mem t W⟩

theorem padF_Kfr (t : ℝ) (W : Frame n N) : padF n (n + N) (Kfr t W) = Kfun t (padF n N W) :=
  padF_eq_of_toMat _ _ (supp_Kfun t (supp_padF W)) rfl

/-- The rotation on `I × F∞(n)`. -/
def homBaseFun (p : I × Finf n) : Finf n :=
  ⟨Kfun p.1 p.2.1, by
    obtain ⟨N, W, h⟩ := p.2.2
    exact ⟨n + N, Kfr p.1 W, by rw [padF_Kfr, h]⟩⟩

theorem homBaseFun_stg (t : I) (W : Frame n N) : homBaseFun (t, stgF n N W) = stgF n (n + N) (Kfr t W) :=
  Subtype.ext (padF_Kfr (t : ℝ) W).symm

theorem continuous_Kfr : Continuous fun p : I × Frame n N => Kfr (p.1 : ℝ) p.2 := by
  refine Continuous.subtype_mk (continuous_matrix fun i a => ?_) _
  simp only [toMat_apply, Kfun, shFun]
  have hp : ∀ j, Continuous fun p : I × Frame n N => padF n N p.2 j a := fun j =>
    (continuous_apply a).comp ((continuous_apply j).comp ((continuous_padF n N).comp continuous_snd))
  have hs : Continuous fun p : I × Frame n N => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  refine ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul hs))).mul
    ?_).add ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul hs))).mul
      continuous_const)
  split_ifs
  · exact hp _
  · exact continuous_const

theorem continuous_homBaseFun : Continuous (homBaseFun (n := n)) :=
  Union.continuous_of_stg_prod _ fun N => by
    have : (fun p : I × Frame n N => homBaseFun (p.1, stgF n N p.2)) =
        fun p => stgF n (n + N) (Kfr p.1 p.2) := funext fun p => homBaseFun_stg p.1 p.2
    rw [this]
    exact (Union.continuous_stg _ _).comp continuous_Kfr

/-- The standard frame of `F(n,n)`. -/
def oneFrame (n : ℕ) : Frame n n :=
  ⟨1, by change (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ * 1 = 1; rw [conjTranspose_one, Matrix.mul_one]⟩

theorem eFun_mem : ∃ (N : ℕ) (W : Frame n N), padF n N W = eFun n :=
  ⟨n, oneFrame n, padF_eq_of_toMat (oneFrame n) (eFun n) (supp_eFun n) (by rw [toMat_eFun]; rfl)⟩

/-- The standard frame `e∞ ∈ F∞(n)`. -/
def eInf (n : ℕ) : Finf n := ⟨eFun n, eFun_mem⟩

/-- **`shInf ≃ const e∞` on `F∞(n)`.** -/
def homotopyBase : ContinuousMap.Homotopy ⟨shInf, continuous_shInf⟩ (ContinuousMap.const (Finf n) (eInf n)) where
  toFun := homBaseFun
  continuous_toFun := continuous_homBaseFun
  map_zero_left V := by
    apply Subtype.ext
    funext i a
    change Kfun 0 V.1 i a = shFun V.1 i a
    simp [Kfun]
  map_one_left V := by
    apply Subtype.ext
    funext i a
    change Kfun 1 V.1 i a = eFun n i a
    simp [Kfun]

/-- **`F∞(n)` is contractible.** -/
theorem contractibleSpace_Finf (n : ℕ) : ContractibleSpace (Finf n) :=
  (contractible_iff_id_nullhomotopic _).2 ⟨eInf n, ⟨homotopyShift.trans homotopyBase⟩⟩

end StableAdams.ConnectiveComplexKTheory.KGeom
