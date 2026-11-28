module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Instances.Matrix
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Corners of value matrices, the canonical rotation, and β-side unitary arrows of `S⁻¹𝒰`

* **`toM S A`**: the `S × S` corner of a value matrix, as a matrix over `Fin S`. It is multiplicative at size `S`
  (`toM_mmV`), commutes with conjugate transposes (`toM_ctV`), and determines values supported in `[0, S)²`
  (`eq_of_toM`). **`mmV_size_le`** raises the inner size of a product under a support hypothesis;
* **`rotW B E c s = 1 + (c − 1)(BB* + EE*) + s(EB* − BE*)`**: for partial isometries `B, E` with the same initial
  projection `D` and orthogonal ranges (**`RotRel`**), and `c² + s² = 1`, this is unitary (`rotW_unitary`,
  `rotW_unitary'`), equals `1` at `(c, s) = (1, 0)` (`rotW_one_zero`) and sends `B` to `cB + sE` (`rotW_mul_B`);
* **`betaArr a N W`**: for a unitary `W` of `ℂ^N`, the automorphism `(1, W, 0)` of the object `(a, N)` of `S⁻¹𝒰`,
  and **`sComp_betaArr_comm`**: it commutes, after any arrow `u`, with every arrow `(g, 1, 0)` of `𝒯` at level `N`;
* **`sComp_beta_tel`**: precomposition with an arrow of `𝒯` does not change `β`.
-/

noncomputable section

open Finset Matrix

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.Graded

/-! ### Corners -/

/-- **The `S × S` corner** of a value matrix. -/
def toM (S : ℕ) (A : ℕ → ℕ → ℂ) : Matrix (Fin S) (Fin S) ℂ := fun i j => A i j

theorem toM_mmV (S : ℕ) (A B : ℕ → ℕ → ℂ) : toM S (mmV S A B) = toM S A * toM S B := by
  ext i j
  simp only [toM, mmV, Matrix.mul_apply]
  exact Finset.sum_range (fun m => A i m * B m j)

theorem toM_ctV (S : ℕ) (A : ℕ → ℕ → ℂ) : toM S (ctV A) = (toM S A)ᴴ := by
  ext i j; simp [toM, ctV, Matrix.conjTranspose_apply]

theorem toM_add (S : ℕ) (A B : ℕ → ℕ → ℂ) : toM S (A + B) = toM S A + toM S B := rfl

theorem toM_zero (S : ℕ) : toM S 0 = 0 := rfl

theorem toM_idV (S : ℕ) : toM S (idV S) = 1 := by
  ext i j
  simp only [toM, idV, Matrix.one_apply, Fin.ext_iff, i.2, and_true]

theorem toM_mext (S : ℕ) (X : Matrix (Fin S) (Fin S) ℂ) : toM S (mext X) = X := by
  ext i j; simp [toM, mext, i.2, j.2]

theorem RS_mext (S : ℕ) (X : Matrix (Fin S) (Fin S) ℂ) : RS S S (mext X) := fun k l h => mext_supp X k l h

theorem eq_of_toM {S : ℕ} {X Y : ℕ → ℕ → ℂ} (hX : RS S S X) (hY : RS S S Y) (h : toM S X = toM S Y) : X = Y := by
  funext k l
  by_cases hk : k < S ∧ l < S
  · exact congrFun (congrFun h ⟨k, hk.1⟩) ⟨l, hk.2⟩
  · rw [hX k l (by omega), hY k l (by omega)]

/-- Raising the inner size of a product. -/
theorem mmV_size_le {n S : ℕ} (h : n ≤ S) {A B : ℕ → ℕ → ℂ} (hA : ∀ k l, n ≤ l → A k l = 0) :
    mmV n A B = mmV S A B := by
  funext k l
  simp only [mmV]
  exact Finset.sum_subset (Finset.range_subset_range.2 h) fun m _ hm => by
    rw [hA k m (by simpa using hm), zero_mul]

theorem mmV_size_le' {n S : ℕ} (h : n ≤ S) {A B : ℕ → ℕ → ℂ} (hB : ∀ k l, n ≤ k → B k l = 0) :
    mmV n A B = mmV S A B := by
  funext k l
  simp only [mmV]
  exact Finset.sum_subset (Finset.range_subset_range.2 h) fun m _ hm => by
    rw [hB m l (by simpa using hm), mul_zero]

theorem colsMM {N c : ℕ} (A : ℕ → ℕ → ℂ) {B : ℕ → ℕ → ℂ} (hB : ∀ k l, c ≤ l → B k l = 0) :
    ∀ k l, c ≤ l → mmV N A B k l = 0 := fun k l hl => by
  simp only [mmV]; exact Finset.sum_eq_zero fun p _ => by rw [hB p l hl, mul_zero]

theorem RS_ctV_ctV_mmV {N : ℕ} {X : ℕ → ℕ → ℂ} (hX : RS N N X) : RS N N (mmV N (ctV X) X) :=
  RS_mmV (rowS (RS_ctV hX)) (colS hX)

theorem RS_mmV_ctV {N : ℕ} {X : ℕ → ℕ → ℂ} (hX : RS N N X) : RS N N (mmV N X (ctV X)) :=
  RS_mmV (rowS hX) (colS (RS_ctV hX))

/-! ### The canonical rotation -/

section Rot

variable {S : ℕ} (B E : Matrix (Fin S) (Fin S) ℂ)

/-- Partial isometries with the same initial projection and orthogonal ranges. -/
structure RotRel (D : Matrix (Fin S) (Fin S) ℂ) : Prop where
  bb : Bᴴ * B = D
  ee : Eᴴ * E = D
  eb : Eᴴ * B = 0
  bd : B * D = B
  ed : E * D = E

/-- The projection onto the span of the two ranges. -/
def rotP : Matrix (Fin S) (Fin S) ℂ := B * Bᴴ + E * Eᴴ

/-- The infinitesimal rotation `B ↦ E`, `E ↦ −B`. -/
def rotJ : Matrix (Fin S) (Fin S) ℂ := E * Bᴴ - B * Eᴴ

/-- **The rotation** with cosine `c` and sine `s`. -/
def rotW (c s : ℝ) : Matrix (Fin S) (Fin S) ℂ := 1 + ((c : ℂ) - 1) • rotP B E + (s : ℂ) • rotJ B E

theorem rotP_ct : (rotP B E)ᴴ = rotP B E := by
  simp [rotP, Matrix.conjTranspose_add, Matrix.conjTranspose_mul]

theorem rotJ_ct : (rotJ B E)ᴴ = -rotJ B E := by
  simp [rotJ, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]

theorem star_ofReal_sub_one (c : ℝ) : star ((c : ℂ) - 1) = (c : ℂ) - 1 := by
  rw [star_sub, star_one, Complex.star_def, Complex.conj_ofReal]

theorem star_ofReal' (s : ℝ) : star (s : ℂ) = s := Complex.conj_ofReal s

theorem rotW_ct (c s : ℝ) : (rotW B E c s)ᴴ = 1 + ((c : ℂ) - 1) • rotP B E - (s : ℂ) • rotJ B E := by
  rw [rotW, Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, rotP_ct, rotJ_ct, star_ofReal_sub_one, star_ofReal', smul_neg, ← sub_eq_add_neg]

theorem rotW_one_zero : rotW B E 1 0 = 1 := by simp [rotW]

variable {B E} {D : Matrix (Fin S) (Fin S) ℂ} (h : RotRel B E D)
include h

theorem RotRel.be : Bᴴ * E = 0 := by
  have := congrArg Matrix.conjTranspose h.eb
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at this

theorem RotRel.bbX (X : Matrix (Fin S) (Fin S) ℂ) : Bᴴ * (B * X) = D * X := by rw [← Matrix.mul_assoc, h.bb]
theorem RotRel.eeX (X : Matrix (Fin S) (Fin S) ℂ) : Eᴴ * (E * X) = D * X := by rw [← Matrix.mul_assoc, h.ee]
theorem RotRel.ebX (X : Matrix (Fin S) (Fin S) ℂ) : Eᴴ * (B * X) = 0 := by
  rw [← Matrix.mul_assoc, h.eb, Matrix.zero_mul]
theorem RotRel.beX (X : Matrix (Fin S) (Fin S) ℂ) : Bᴴ * (E * X) = 0 := by
  rw [← Matrix.mul_assoc, h.be, Matrix.zero_mul]
theorem RotRel.bdX (X : Matrix (Fin S) (Fin S) ℂ) : B * (D * X) = B * X := by rw [← Matrix.mul_assoc, h.bd]
theorem RotRel.edX (X : Matrix (Fin S) (Fin S) ℂ) : E * (D * X) = E * X := by rw [← Matrix.mul_assoc, h.ed]

theorem RotRel.PP : rotP B E * rotP B E = rotP B E := by
  simp only [rotP, add_mul, mul_add, Matrix.mul_assoc, h.bbX, h.eeX, h.ebX, h.beX, h.bdX, h.edX, Matrix.mul_zero,
    add_zero, zero_add]

theorem RotRel.PJ : rotP B E * rotJ B E = rotJ B E := by
  simp only [rotP, rotJ, add_mul, mul_add, mul_sub, sub_mul, Matrix.mul_assoc, h.bbX, h.eeX, h.ebX, h.beX, h.bdX,
    h.edX, Matrix.mul_zero, add_zero, zero_add, sub_zero, zero_sub]

theorem RotRel.JP : rotJ B E * rotP B E = rotJ B E := by
  simp only [rotP, rotJ, add_mul, mul_add, mul_sub, sub_mul, Matrix.mul_assoc, h.bbX, h.eeX, h.ebX, h.beX, h.bdX,
    h.edX, Matrix.mul_zero, add_zero, zero_add, sub_zero, zero_sub]
  abel

theorem RotRel.JJ : rotJ B E * rotJ B E = -rotP B E := by
  simp only [rotP, rotJ, mul_sub, sub_mul, Matrix.mul_assoc, h.bbX, h.eeX, h.ebX, h.beX, h.bdX, h.edX,
    Matrix.mul_zero, sub_zero, zero_sub]
  abel

theorem RotRel.PB : rotP B E * B = B := by
  simp only [rotP, add_mul, Matrix.mul_assoc, h.bb, h.eb, h.bd, Matrix.mul_zero, add_zero]

theorem RotRel.JB : rotJ B E * B = E := by
  simp only [rotJ, sub_mul, Matrix.mul_assoc, h.bb, h.eb, h.ed, Matrix.mul_zero, sub_zero]

omit h in
theorem coef_zero' {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ((c : ℂ) - 1) * ((c : ℂ) - 1) + 2 * ((c : ℂ) - 1) + (s : ℂ) * (s : ℂ) = 0 := by
  have : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  linear_combination this

/-- **The rotation is unitary.** -/
theorem rotW_unitary {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) : (rotW B E c s)ᴴ * rotW B E c s = 1 := by
  rw [rotW_ct, rotW]
  have key : (1 + ((c : ℂ) - 1) • rotP B E - (s : ℂ) • rotJ B E) * (1 + ((c : ℂ) - 1) • rotP B E + (s : ℂ) • rotJ B E) =
      1 + (((c : ℂ) - 1) * ((c : ℂ) - 1) + 2 * ((c : ℂ) - 1) + (s : ℂ) * (s : ℂ)) • rotP B E := by
    simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, h.PP, h.PJ,
      h.JP, h.JJ, smul_neg]
    module
  rw [key, coef_zero' hcs, zero_smul, add_zero]

theorem rotW_unitary' {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) : rotW B E c s * (rotW B E c s)ᴴ = 1 := by
  rw [rotW_ct, rotW]
  have key : (1 + ((c : ℂ) - 1) • rotP B E + (s : ℂ) • rotJ B E) * (1 + ((c : ℂ) - 1) • rotP B E - (s : ℂ) • rotJ B E) =
      1 + (((c : ℂ) - 1) * ((c : ℂ) - 1) + 2 * ((c : ℂ) - 1) + (s : ℂ) * (s : ℂ)) • rotP B E := by
    simp only [add_mul, mul_add, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, h.PP, h.PJ,
      h.JP, h.JJ, smul_neg]
    module
  rw [key, coef_zero' hcs, zero_smul, add_zero]

/-- **The rotation sends `B` to `cB + sE`.** -/
theorem rotW_mul_B (c s : ℝ) : rotW B E c s * B = (c : ℂ) • B + (s : ℂ) • E := by
  simp only [rotW, add_mul, one_mul, smul_mul_assoc, h.PB, h.JB]
  module

end Rot

theorem continuous_rotW {X : Type*} [TopologicalSpace X] {S : ℕ} {B E : X → Matrix (Fin S) (Fin S) ℂ}
    {c s : X → ℝ} (hB : Continuous B) (hE : Continuous E) (hc : Continuous c) (hs : Continuous s) :
    Continuous fun x => rotW (B x) (E x) (c x) (s x) := by
  unfold rotW rotP rotJ
  refine (continuous_const.add (((Complex.continuous_ofReal.comp hc).sub continuous_const).smul
    ((hB.matrix_mul hB.matrix_conjTranspose).add (hE.matrix_mul hE.matrix_conjTranspose)))).add
    ((Complex.continuous_ofReal.comp hs).smul
      ((hE.matrix_mul hB.matrix_conjTranspose).sub (hB.matrix_mul hE.matrix_conjTranspose)))

theorem continuous_toM (S : ℕ) : Continuous (toM S) :=
  continuous_matrix fun i j => (continuous_apply (j : ℕ)).comp (continuous_apply (i : ℕ))

theorem continuous_mext (S : ℕ) : Continuous (mext (i := S)) := by
  refine continuous_pi fun k => continuous_pi fun l => ?_
  simp only [mext]
  split_ifs with h
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const

/-! ### The β-side unitary arrows -/

theorem mmV_ct_mext (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) (h : Wᴴ * W = 1) :
    mmV N (ctV (mext W)) (mext W) = idV N :=
  eq_of_toM (RS_ctV_ctV_mmV (RS_mext N W)) (RS_idV N) (by rw [toM_mmV, toM_ctV, toM_mext, toM_idV, h])

theorem mmV_mext_ct (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) (h : W * Wᴴ = 1) :
    mmV N (mext W) (ctV (mext W)) = idV N :=
  eq_of_toM (RS_mmV_ctV (RS_mext N W)) (RS_idV N) (by rw [toM_mmV, toM_ctV, toM_mext, toM_idV, h])

/-- **The automorphism `(1, W, 0)` of `(a, N)`**, for a unitary `W` of `ℂ^N`. -/
def betaArr (a N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) : SMor where
  m := a
  n := N
  M := a
  N := N
  α := idV a
  β := mext W
  φ := 0
  hrank := Nat.add_comm _ _
  sα := RS_idV a
  sβ := RS_mext N W
  sφ := RS_zero _ _
  e1 := by rw [ctV_idV, mmV_idV_left (rowS (RS_idV a)) le_rfl]
  e2 := mmV_ct_mext N W h1
  e3 := by rw [ctV_zero, mmV_zero_right, zero_add]; exact mmV_mext_ct N W h2
  e4 := by rw [mmV_zero_left, zero_add, ctV_idV, mmV_idV_left (rowS (RS_idV a)) le_rfl]
  e5 := mmV_zero_right _ _
  e6 := mmV_zero_left _ _

theorem betaArr_congr {a a' N : ℕ} {W W' : Matrix (Fin N) (Fin N) ℂ} (ea : a = a') (eW : W = W') (h1 h2 h1' h2') :
    betaArr a N W h1 h2 = betaArr a' N W' h1' h2' := by
  subst ea; subst eW; rfl

/-- **Precomposition with an arrow of `𝒯` does not change `β`.** -/
theorem sComp_beta_tel (f g : SMor) (h : (f.M, f.N) = (g.m, g.n)) (hg : g.β = idV g.n) : (sComp f g h).β = f.β := by
  have hN : f.N = g.n := congrArg Prod.snd h
  change mmV g.n g.β f.β = f.β
  rw [hg]
  exact mmV_idV_left (fun k l hk => rowS f.sβ k l (by omega)) le_rfl

/-- **Fields of the composite with a β-side arrow.** -/
theorem sComp_betaArr_alpha (u : SMor) (N : ℕ) (W) (h1 h2) (h) : (sComp u (betaArr u.M N W h1 h2) h).α = u.α := by
  change mmV u.M (idV u.M) u.α = u.α
  exact mmV_idV_left (rowS u.sα) le_rfl

theorem sComp_betaArr_beta (u : SMor) (N : ℕ) (W) (h1 h2) (h) :
    (sComp u (betaArr u.M N W h1 h2) h).β = mmV N (mext W) u.β := rfl

theorem sComp_betaArr_phi (u : SMor) (N : ℕ) (W) (h1 h2) (h) :
    (sComp u (betaArr u.M N W h1 h2) h).φ = mmV N u.φ (ctV (mext W)) := by
  change mmV N (mmV u.M (idV u.M) u.φ) (ctV (mext W)) + 0 = _
  rw [add_zero, mmV_idV_left (rowS u.sφ) le_rfl]

/-- **The β-side automorphisms commute with the level arrows of `𝒯`**, after any arrow `u` into level `N`. -/
theorem sComp_betaArr_comm (u g : SMor) (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) (h1 h2)
    (hN : u.N = N) (hgn : g.n = N) (hgN : g.N = N) (hgβ : g.β = idV g.n)
    (hgφ : g.φ = 0) (e1 e2 e3 e4) :
    sComp (sComp u (betaArr u.M N W h1 h2) e1) g e2 = sComp (sComp u g e3) (betaArr g.M N W h1 h2) e4 := by
  refine SMor.ext rfl rfl (by rfl) (by change g.N = N; exact hgN) ?_ ?_ ?_
  · change mmV g.m g.α (sComp u (betaArr u.M N W h1 h2) e1).α = mmV g.M (idV g.M) (mmV g.m g.α u.α)
    rw [sComp_betaArr_alpha, mmV_idV_left (rowsMM _ (rowS g.sα)) le_rfl]
  · change mmV g.n g.β (mmV N (mext W) u.β) = mmV N (mext W) (mmV g.n g.β u.β)
    rw [hgβ, hgn, mmV_idV_left (rowsMM _ (rowS (RS_mext N W))) le_rfl,
      mmV_idV_left (fun k l hk => rowS u.sβ k l (by omega)) le_rfl]
  · change mmV g.n (mmV g.m g.α (sComp u (betaArr u.M N W h1 h2) e1).φ) (ctV g.β) + g.φ =
      mmV N (mmV g.M (idV g.M) (mmV g.n (mmV g.m g.α u.φ) (ctV g.β) + g.φ)) (ctV (mext W)) + 0
    rw [sComp_betaArr_phi, hgφ, add_zero, add_zero, add_zero, hgβ, ctV_idV, hgn,
      mmV_idV_right (colsMM _ (colsMM _ (colS (RS_ctV (RS_mext N W))))) le_rfl,
      mmV_idV_right (colsMM _ (fun k l hl => colS u.sφ k l (by omega))) le_rfl,
      mmV_idV_left (rowsMM _ (rowS g.sα)) le_rfl, mmV_assoc]

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
