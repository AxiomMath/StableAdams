module

public import StableAdams.AlgebraicGeometry.GroupScheme.Monomial.BlockSum
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RankEquality
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Matrix tools for the symmetry lifts

Generic support for the sphere permutative models: the block-swap
permutation, permutation-matrix points of `G_n`, equality transport of `G_n`-points along rank
equalities, and the identification of matrices by their row action.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

section algebra

variable {R : Type*} [CommRing R]

lemma matrix_ext_vecMul {n : ℕ} {M N : Matrix (Fin n) (Fin n) R}
    (h : ∀ v, Matrix.vecMul v M = Matrix.vecMul v N) : M = N := by
  ext a b
  have := congrFun (h (Pi.single a 1)) b
  simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using this

/-- The block swap of `Fin (i + j)`: position `k` of the swapped tuple. -/
def blockSwap (i j : ℕ) : Equiv.Perm (Fin (i + j)) :=
  (finCongr (Nat.add_comm i j)).trans finAddFlip

lemma append_comp_blockSwap {α : Type*} {i j : ℕ} (a : Fin i → α) (b : Fin j → α) :
    Fin.append a b ∘ blockSwap i j = Fin.append b a ∘ finCongr (Nat.add_comm i j) := by
  funext k
  simp only [Function.comp_apply, blockSwap, Equiv.trans_apply]
  refine Fin.addCases (fun r => ?_) (fun r => ?_) (finCongr (Nat.add_comm i j) k)
  · rw [finAddFlip_apply_castAdd, Fin.append_right, Fin.append_left]
  · rw [finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]

lemma vecMul_monoMat_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → R) :
    Matrix.vecMul x (monoMat σ fun _ => (1 : R)) = x ∘ σ := by
  rw [vecMul_monoMat]; funext j; simp

lemma vecMul_reindex {n m : ℕ} (h : n = m) (x : Fin m → R) (M : Matrix (Fin n) (Fin n) R) :
    Matrix.vecMul x (Matrix.reindex (finCongr h) (finCongr h) M) =
      Matrix.vecMul (x ∘ finCongr h) M ∘ (finCongr h).symm := by
  subst h; simp

end algebra

variable {B : Scheme.{0}} {T : Over B}

lemma glEquiv_cast {a b : ℕ} (h : a = b) (g : T ⟶ GLn B a) :
    (glEquiv T (g ≫ eqToHom (congrArg (GLn B) h))).1 =
      Matrix.reindex (finCongr h) (finCongr h) (glEquiv T g).1 := by
  subst h; simp

/-- The permutation-matrix point `M_π` of `G_n` (row action `x ↦ x ∘ π`). -/
noncomputable def permPt {n : ℕ} (π : Equiv.Perm (Fin n)) : 𝟙_ (Over B) ⟶ GLn B n :=
  (glEquiv _).symm (monoGL π fun _ => 1)

lemma glEquiv_permPt {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (glEquiv T (toUnit T ≫ permPt π)).1 = monoMat π fun _ => 1 := by
  rw [permPt, glEquiv_comp, Equiv.apply_symm_apply, monoGL_map]
  simp [monoGL]

section blocks

variable {R : Type*} [CommRing R]

lemma append_split {n m : ℕ} {α : Type*} (v : Fin (n + m) → α) :
    v = Fin.append (v ∘ Fin.castAdd m) (v ∘ Fin.natAdd n) := by
  funext k
  refine Fin.addCases (fun r => ?_) (fun r => ?_) k <;> simp

lemma comp_finCongr_finCongr {α : Type*} {a b : ℕ} (f : Fin a → α) (h : b = a) (h' : a = b) :
    (f ∘ finCongr h) ∘ finCongr h' = f := by
  funext k; simp

lemma vecMul_swap {i j : ℕ} (a : Fin i → R) (b : Fin j → R) :
    Matrix.vecMul (Fin.append a b) (monoMat (blockSwap i j) fun _ => (1 : R)) =
      Fin.append b a ∘ finCongr (Nat.add_comm i j) := by
  rw [vecMul_monoMat_one, append_comp_blockSwap]

/-- Naturality of the block swap: `diag(g, h) M_π = M_π · diag(h, g)` (after the rank cast). -/
lemma blockMat_mul_swap {i j : ℕ} (g : Matrix (Fin i) (Fin i) R) (h : Matrix (Fin j) (Fin j) R) :
    blockMat g h * monoMat (blockSwap i j) (fun _ => 1) =
      monoMat (blockSwap i j) (fun _ => 1) *
        Matrix.reindex (finCongr (Nat.add_comm j i)) (finCongr (Nat.add_comm j i)) (blockMat h g) := by
  apply matrix_ext_vecMul
  intro v
  rw [append_split v, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, vecMul_blockMat, vecMul_swap,
    vecMul_swap, vecMul_reindex, comp_finCongr_finCongr, vecMul_blockMat]
  funext k; simp

/-- The block swap is an involution: `M_{π_{i,j}} M_{π_{j,i}} = 1` (after the rank cast). -/
lemma swap_mul_swap {i j : ℕ} :
    monoMat (blockSwap i j) (fun _ => (1 : R)) *
        Matrix.reindex (finCongr (Nat.add_comm j i)) (finCongr (Nat.add_comm j i))
          (monoMat (blockSwap j i) fun _ => 1) = 1 := by
  apply matrix_ext_vecMul
  intro v
  rw [append_split v, ← Matrix.vecMul_vecMul, vecMul_swap, vecMul_reindex, comp_finCongr_finCongr,
    vecMul_swap, Matrix.vecMul_one]
  funext k; simp

/-- Associativity of block matrices (after the rank cast). -/
lemma blockMat_assoc {i j k : ℕ} (g : Matrix (Fin i) (Fin i) R) (h : Matrix (Fin j) (Fin j) R)
    (l : Matrix (Fin k) (Fin k) R) :
    Matrix.reindex (finCongr (Nat.add_assoc i j k)) (finCongr (Nat.add_assoc i j k))
        (blockMat (blockMat g h) l) = blockMat g (blockMat h l) := by
  apply matrix_ext_vecMul
  intro v
  obtain ⟨a, bc, rfl⟩ : ∃ a bc, v = Fin.append a bc := ⟨_, _, append_split v⟩
  obtain ⟨b, c, rfl⟩ : ∃ b c, bc = Fin.append b c := ⟨_, _, append_split bc⟩
  have e : Fin.append a (Fin.append b c) ∘ finCongr (Nat.add_assoc i j k) =
      Fin.append (Fin.append a b) c := by
    rw [Fin.append_assoc]; funext r; simp
  rw [vecMul_reindex, e, vecMul_blockMat, vecMul_blockMat, vecMul_blockMat, vecMul_blockMat,
    Fin.append_assoc]
  funext r; simp

end blocks

section perms

lemma blockSwap_val {i j : ℕ} (k : Fin (i + j)) :
    (blockSwap i j k).val = if k.val < j then k.val + i else k.val - j := by
  have key : ∀ r : Fin (j + i), (finAddFlip r : Fin (i + j)).val =
      if r.val < j then r.val + i else r.val - j := by
    intro r
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · rw [finAddFlip_apply_castAdd]; simp [r.isLt]; omega
    · rw [finAddFlip_apply_natAdd]; simp
  have := key (finCongr (Nat.add_comm i j) k)
  simpa [blockSwap] using this

lemma blockPerm_val {i j : ℕ} (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) (k : Fin (i + j)) :
    (blockPerm σ τ k).val =
      if h : k.val < i then (σ ⟨k, h⟩).val else i + (τ ⟨k - i, by omega⟩).val :=
  Equiv.Perm.val_blockSum₂ σ τ k

/-- This block swap is the inverse of the symmetry `σ_{i,j}` (`Equiv.Perm.blockSwap`): it moves the
first `j` positions behind the last `i`. -/
lemma blockSwap_eq_inv (i j : ℕ) : blockSwap i j = (Equiv.Perm.blockSwap i j)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  refine Equiv.ext fun k => Fin.ext ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.Perm.val_blockSwap, blockSwap_val]
  split_ifs <;> omega

/-- The hexagon for block swaps, as permutations. -/
lemma blockSwap_hexagon (i j k : ℕ) :
    (finCongr (Nat.add_assoc i j k)).permCongr (blockSwap (i + j) k) =
      blockPerm 1 (blockSwap j k) *
        (finCongr (rankHex i j k)).permCongr
          (blockPerm (blockSwap i k) 1) := by
  ext r
  simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, Equiv.Perm.mul_apply,
    finCongr_symm, blockSwap_val, blockPerm_val, Equiv.Perm.one_apply]
  split_ifs <;> simp_all <;> omega

end perms

section monoMats

variable {R : Type*} [CommRing R]

lemma reindex_monoMat {n m : ℕ} (h : n = m) (π : Equiv.Perm (Fin n)) :
    Matrix.reindex (finCongr h) (finCongr h) (monoMat π fun _ => (1 : R)) =
      monoMat ((finCongr h).permCongr π) fun _ => 1 := by
  apply matrix_ext_vecMul
  intro v
  rw [vecMul_reindex, vecMul_monoMat_one, vecMul_monoMat_one]
  funext r; simp [Equiv.permCongr_apply]

lemma monoMat_one_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (monoMat σ fun _ => (1 : R)) * monoMat τ (fun _ => 1) = monoMat (σ * τ) fun _ => 1 := by
  rw [monoMat_mul]; simp

lemma blockMat_monoMat_one {i j : ℕ} (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) :
    blockMat (monoMat σ fun _ => (1 : R)) (monoMat τ fun _ => 1) =
      monoMat (blockPerm σ τ) fun _ => 1 := by
  rw [blockMat_monoMat]
  congr 1
  funext r
  refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;> simp

lemma one_eq_monoMat {n : ℕ} : (1 : Matrix (Fin n) (Fin n) R) = monoMat 1 fun _ => 1 :=
  monoMat_one.symm

/-- The hexagon for the block-swap matrices. -/
lemma swap_hexagon (i j k : ℕ) :
    Matrix.reindex (finCongr (Nat.add_assoc i j k)) (finCongr (Nat.add_assoc i j k))
        (monoMat (blockSwap (i + j) k) fun _ => (1 : R)) =
      blockMat 1 (monoMat (blockSwap j k) fun _ => 1) *
        Matrix.reindex (finCongr (rankHex i j k))
          (finCongr (rankHex i j k))
          (blockMat (monoMat (blockSwap i k) fun _ => 1) 1) := by
  rw [one_eq_monoMat, one_eq_monoMat, blockMat_monoMat_one, blockMat_monoMat_one, reindex_monoMat,
    reindex_monoMat, monoMat_one_mul, blockSwap_hexagon]

end monoMats

end StableAdams.AlgebraicPermutativeCategories
