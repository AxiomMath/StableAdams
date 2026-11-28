module

public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.BlockSmash
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.ExtensionByZero
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Algebra.Group.Units
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The graded objects and labels of the general-linear category

* `SphX i ⊆ (ℂ^i)⁺`: all of the one-point compactification for `i > 0`, and the single finite
  point for `i = 0`.  The degree-zero object is a point, as in `general-linear-gamma-spaces`; the
  two-point space `OnePoint (Fin 0 → ℂ)` is *not* used as `𝕊^0`.
* `tXs`: the block smash `𝕊^i × 𝕊^j → 𝕊^{i+j}` (`csSmash`, concatenation of finite points).
* `actX`: the right action `x · a = a⁻¹ x` of `GL_i`.
* `sigU i j`: the block-transposition permutation matrix in `GL_{i+j}`, the constant symmetry
  label.
* value maps `valX`, `valG` (injective) and their formulas.
-/

noncomputable section

open StableAdams.PolarDeformationRetraction OnePoint Matrix Finset

namespace StableAdams.ConnectiveComplexKTheory.Graded

/-! ### Block sums on values -/

theorem mext_blockSum {i j : ℕ} (A : Mat i) (B : Mat j) :
    mext (StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum A B) = blk i (mext A) (mext B) := by
  funext k l
  simp only [blk]
  by_cases hk : k < i <;> by_cases hl : l < i
  · rw [ite_eq_left hk, ite_eq_left hl]
    have e1 : (⟨k, by omega⟩ : Fin (i + j)) = Fin.castAdd j ⟨k, hk⟩ := rfl
    have e2 : (⟨l, by omega⟩ : Fin (i + j)) = Fin.castAdd j ⟨l, hl⟩ := rfl
    simp only [mext, show k < i + j by omega, show l < i + j by omega, hk, hl, and_self,
      dite_true]
    rw [e1, e2, StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum_apply_castAdd_castAdd]
  · rw [ite_eq_left hk, ite_eq_right hl]
    by_cases hl2 : l < i + j
    · have e1 : (⟨k, by omega⟩ : Fin (i + j)) = Fin.castAdd j ⟨k, hk⟩ := rfl
      have e2 : (⟨l, hl2⟩ : Fin (i + j)) = Fin.natAdd i ⟨l - i, by omega⟩ :=
        Fin.ext (by simp; omega)
      simp only [mext, show k < i + j by omega, hl2, and_self, dite_true]
      rw [e1, e2, StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum, Matrix.reindex_apply,
        Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂]
      rfl
    · simp [mext, hl2]
  · rw [ite_eq_right hk, ite_eq_left hl]
    by_cases hk2 : k < i + j
    · have e1 : (⟨k, hk2⟩ : Fin (i + j)) = Fin.natAdd i ⟨k - i, by omega⟩ :=
        Fin.ext (by simp; omega)
      have e2 : (⟨l, by omega⟩ : Fin (i + j)) = Fin.castAdd j ⟨l, hl⟩ := rfl
      simp only [mext, hk2, show l < i + j by omega, and_self, dite_true]
      rw [e1, e2, StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum, Matrix.reindex_apply,
        Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₁]
      rfl
    · simp [mext, hk2]
  · rw [ite_eq_right hk, ite_eq_right hl]
    by_cases h2 : k < i + j ∧ l < i + j
    · have e1 : (⟨k, h2.1⟩ : Fin (i + j)) = Fin.natAdd i ⟨k - i, by omega⟩ :=
        Fin.ext (by simp; omega)
      have e2 : (⟨l, h2.2⟩ : Fin (i + j)) = Fin.natAdd i ⟨l - i, by omega⟩ :=
        Fin.ext (by simp; omega)
      have h3 : k - i < j ∧ l - i < j := ⟨by omega, by omega⟩
      simp only [mext, h2, h3, and_self, dite_true]
      rw [e1, e2, StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum_apply_natAdd_natAdd]
    · have h3 : ¬ (k - i < j ∧ l - i < j) := by omega
      simp only [mext, h2, h3, dite_false]

/-! ### The graded spheres -/

/-- `𝕊^i`: the one-point compactification of `ℂ^i` for `i > 0`, the point `{0}` for `i = 0`. -/
def SphX (i : ℕ) : Type := {x : CS (Fin i) // i = 0 → x ≠ ∞}

instance (i : ℕ) : TopologicalSpace (SphX i) := instTopologicalSpaceSubtype

instance (i : ℕ) : TopologicalSpace.MetrizableSpace (SphX i) :=
  (Topology.IsEmbedding.subtypeVal (p := fun x : CS (Fin i) => i = 0 → x ≠ ∞)).metrizableSpace

instance (i : ℕ) : T2Space (SphX i) := inferInstanceAs (T2Space {x : CS (Fin i) // _})

instance (i : ℕ) : SequentialSpace (SphX i) := inferInstance

instance : Subsingleton (SphX 0) := ⟨fun x y => by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  induction x using OnePoint.rec with
  | infty => exact absurd rfl (hx rfl)
  | coe v =>
    induction y using OnePoint.rec with
    | infty => exact absurd rfl (hy rfl)
    | coe w => exact Subtype.ext (congrArg (fun u : Fin 0 → ℂ => (u : CS (Fin 0))) (Subsingleton.elim v w))⟩

/-- For `i > 0`, `𝕊^i` is all of `(ℂ^i)⁺`. -/
def sphXHomeo {i : ℕ} (hi : 0 < i) : SphX i ≃ₜ CS (Fin i) where
  toFun x := x.1
  invFun x := ⟨x, fun h => absurd h (by omega)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- The value of a point. -/
def valO {i : ℕ} (x : CS (Fin i)) : Option (ℕ → ℂ) := Option.map vext x

theorem valO_coe {i : ℕ} (v : Fin i → ℂ) : valO ((v : CS (Fin i))) = Option.some (vext v) := rfl

theorem valO_infty {i : ℕ} : valO (∞ : CS (Fin i)) = none := rfl

theorem valO_injective (i : ℕ) : Function.Injective (valO (i := i)) := by
  intro x y h
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd h (by simp [valO_infty, valO_coe])
  | coe v =>
    induction y using OnePoint.rec with
    | infty => exact absurd h (by simp [valO_infty, valO_coe])
    | coe w =>
      rw [valO_coe, valO_coe, Option.some.injEq] at h
      rw [vext_injective i h]

/-- The value of a point of `𝕊^i`. -/
def valX {i : ℕ} (x : SphX i) : Option (ℕ → ℂ) := valO x.1

theorem valX_injective (i : ℕ) : Function.Injective (valX (i := i)) :=
  fun _ _ h => Subtype.ext (valO_injective i h)

/-- The value of a label. -/
def valG {i : ℕ} (g : MatrixUnits i) : ℕ → ℕ → ℂ := mext (g : Mat i)

theorem valG_injective (i : ℕ) : Function.Injective (valG (i := i)) :=
  fun _ _ h => Units.ext (mext_injective i h)

theorem valG_supp {i : ℕ} (g : MatrixUnits i) : MSupp i (valG g) := mext_supp _

theorem valG_mul {i : ℕ} (g h : MatrixUnits i) : valG (g * h) = mmV i (valG g) (valG h) :=
  mext_mul _ _

theorem valG_one (i : ℕ) : valG (1 : MatrixUnits i) = idV i := mext_one i

theorem valG_cast {i j : ℕ} (e : i = j) (g : MatrixUnits i) : valG (e ▸ g) = valG g := by
  subst e; rfl

theorem valG_blockUnits {i j : ℕ} (g : MatrixUnits i) (h : MatrixUnits j) :
    valG (blockUnits i j (g, h)) = blk i (valG g) (valG h) := mext_blockSum _ _

/-! ### Basepoints, tensor and action -/

/-- The basepoint: `∞` for `i > 0`, the unique point for `i = 0`. -/
def ptX : ∀ i, SphX i
  | 0 => ⟨((0 : Fin 0 → ℂ) : CS (Fin 0)), fun _ => OnePoint.coe_ne_infty _⟩
  | k + 1 => ⟨∞, fun h0 => absurd h0 (by omega)⟩

theorem ptX_pos {i : ℕ} (hi : 0 < i) : (ptX i).1 = ∞ := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rfl

theorem valX_ptX_zero : valX (ptX 0) = Option.some (fun _ => 0) := by
  change Option.some (vext (0 : Fin 0 → ℂ)) = _
  congr 1

theorem smash_ne_infty {i j : ℕ} (x : SphX i) (y : SphX j) (h : i + j = 0) :
    csSmash i j (x.1, y.1) ≠ ∞ := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  have hi : i = 0 := by omega
  have hj : j = 0 := by omega
  induction x using OnePoint.rec with
  | infty => exact absurd rfl (hx hi)
  | coe v =>
    induction y using OnePoint.rec with
    | infty => exact absurd rfl (hy hj)
    | coe w => exact OnePoint.coe_ne_infty _

/-- **The block smash** `𝕊^i × 𝕊^j → 𝕊^{i+j}`. -/
def tXs {i j : ℕ} (x : SphX i) (y : SphX j) : SphX (i + j) :=
  ⟨csSmash i j (x.1, y.1), smash_ne_infty x y⟩

/-- Concatenation of values, `∞` absorbing. -/
def catO (i : ℕ) (o o' : Option (ℕ → ℂ)) : Option (ℕ → ℂ) :=
  o.bind fun v => o'.map fun w => cat i v w

theorem valX_tXs {i j : ℕ} (x : SphX i) (y : SphX j) :
    valX (tXs x y) = catO i (valX x) (valX y) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  simp only [valX, tXs]
  induction x using OnePoint.rec with
  | infty => rfl
  | coe v =>
    induction y using OnePoint.rec with
    | infty => simp [csSmash_infty_right, valO_infty, valO_coe, catO]
    | coe w => simp [csSmash_coe, valO_coe, catO, vext_append]

theorem compactAct_ne_infty {i : ℕ} (a : MatrixUnits i) {x : CS (Fin i)} (hx : x ≠ ∞) :
    compactAct a x ≠ ∞ := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe v => rw [compactAct_coe]; exact OnePoint.coe_ne_infty _

/-- **The right action** `x · a = a⁻¹ x`. -/
def actX {i : ℕ} (x : SphX i) (a : MatrixUnits i) : SphX i :=
  ⟨compactAct a⁻¹ x.1, fun h => compactAct_ne_infty _ (x.2 h)⟩

theorem valX_actX {i : ℕ} (x : SphX i) (a : MatrixUnits i) :
    valX (actX x a) = (valX x).map (mvV i (valG a⁻¹)) := by
  obtain ⟨x, hx⟩ := x
  simp only [valX, actX]
  induction x using OnePoint.rec with
  | infty => rfl
  | coe v => simp [compactAct_coe, valO_coe, valG, vext_mulVec]

theorem actX_one {i : ℕ} (x : SphX i) : actX x 1 = x :=
  Subtype.ext (by simp [actX, compactAct_one])

theorem actX_mul {i : ℕ} (x : SphX i) (a b : MatrixUnits i) :
    actX x (a * b) = actX (actX x a) b :=
  Subtype.ext (by simp only [actX, _root_.mul_inv_rev]; rw [compactAct_mul])

theorem continuous_actX (i : ℕ) : Continuous fun p : SphX i × MatrixUnits i => actX p.1 p.2 :=
  (Continuous.compactAct ((continuous_snd).inv) (continuous_subtype_val.comp continuous_fst)).subtype_mk _

theorem continuous_tXs (i j : ℕ) : Continuous fun p : SphX i × SphX j => tXs p.1 p.2 :=
  ((continuous_csSmash i j).comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem tXs_act {i j : ℕ} (x : SphX i) (y : SphX j) (a : MatrixUnits i) (b : MatrixUnits j) :
    actX (tXs x y) (blockUnits i j (a, b)) = tXs (actX x a) (actX y b) :=
  Subtype.ext (csSmash_act i j a b (x.1, y.1)).symm

/-! ### The symmetry label -/

theorem flipN_flipN' {i j l : ℕ} (h : l < i + j) : flipN i j (flipN j i l) = l := by
  unfold flipN; split_ifs <;> omega

/-- The block transposition of `Fin (i + j)`. -/
def flipFin (i j : ℕ) : Equiv.Perm (Fin (i + j)) where
  toFun l := ⟨flipN i j l, flipN_lt l.2⟩
  invFun l := ⟨flipN j i l, flipN_lt' (by omega)⟩
  left_inv l := Fin.ext (flipN_flipN l.2)
  right_inv l := Fin.ext (flipN_flipN' l.2)

/-- **The constant symmetry label** `s_{i,j} ∈ GL_{i+j}`, the block-transposition permutation
matrix. -/
def sigU (i j : ℕ) : MatrixUnits (i + j) := permUnit (Fin (i + j)) (flipFin i j)

theorem mext_monomialMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) (f : ℕ → ℕ)
    (hf : ∀ l : Fin N, (σ l : ℕ) = f l) :
    mext (monomialMatrix σ 1 : Mat N) = permV N f := by
  funext p q
  simp only [mext, permV, monomialMatrix_apply]
  by_cases h : p < N ∧ q < N
  · rw [dite_eq_left h]
    have hpq : ((⟨p, h.1⟩ : Fin N) = σ ⟨q, h.2⟩) ↔ p = f q := by
      rw [Fin.ext_iff, hf]
    by_cases e : p = f q
    · rw [ite_eq_left (hpq.2 e), ite_eq_left ⟨h.1, h.2, e⟩]; rfl
    · rw [ite_eq_right (fun e' => e (hpq.1 e')), ite_eq_right (fun e' => e e'.2.2)]
  · rw [dite_eq_right h, ite_eq_right (fun e => h ⟨e.1, e.2.1⟩)]

theorem valG_sigU (i j : ℕ) : valG (sigU i j) = sigV i j :=
  mext_monomialMatrix _ _ fun _ => rfl

theorem valG_sigU_inv (i j : ℕ) : valG (sigU i j)⁻¹ = permV (i + j) (flipN j i) := by
  show mext (((sigU i j)⁻¹ : MatrixUnits (i + j)) : Mat (i + j)) = _
  rw [sigU, ← map_inv]
  exact mext_monomialMatrix _ _ fun _ => rfl

theorem mvV_permV {N : ℕ} {f g : ℕ → ℕ} (hg : ∀ p, p < N → g p < N)
    (hfg : ∀ p, p < N → f (g p) = p) (hgf : ∀ q, q < N → g (f q) = q) (u : ℕ → ℂ) (p : ℕ) :
    mvV N (permV N f) u p = if p < N then u (g p) else 0 :=
  sum_permV_mul hg hfg hgf u p

/-- **The symmetry label swaps the blocks**: `(x ⊗ y) · s_{i,j} = y ⊗ x`, on values. -/
theorem valX_actX_sigU {i j : ℕ} (x : SphX i) (y : SphX j) :
    valX (actX (tXs x y) (sigU i j)) = catO j (valX y) (valX x) := by
  rw [valX_actX, valX_tXs, valG_sigU_inv]
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  simp only [valX]
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w => rfl
  | coe v =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      simp only [valO_coe, catO, Option.bind_some, Option.map_some, Option.some.injEq]
      funext p
      rw [mvV_permV (g := flipN i j) (fun p hp => flipN_lt hp)
        (fun p hp => flipN_flipN hp) (fun q hq => flipN_flipN' hq)]
      have hv := vext_supp v
      have hw := vext_supp w
      simp only [cat, flipN]
      split_ifs <;> first | rfl | omega | (exact (hv _ (by omega)).symm) |
        (exact (hw _ (by omega)).symm) | (exact (hw _ (by omega))) | (congr 1; omega)

end StableAdams.ConnectiveComplexKTheory.Graded
