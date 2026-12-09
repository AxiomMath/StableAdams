module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.SphereLeg
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.RelabellingMove
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The tensor respects the block-diagonal move in its first factor

* `epsP_val`, `epsT`, `epsT_val`, `epsP_app_left`, `epsP_app_right`: the coordinate identification of a juxtaposition
  (`epsP`, `compTens`), with the block-sum codomain, on the blocks of each factor;
* `bMat_ll`, `bMat_lr`, `bMat_rl`, `bMat_rr`: entries of block sums;
* `liftH0`, `liftH0_ll`, `liftH0_lr`, `liftH0_rl`, `liftH0_rr`: the lift of a frame correction of the first factor to
  the juxtaposition, and its entries;
* `blkPat_liftH0`, `liftH0_mul`, `liftH0_one`, `liftH0_inv`, `liftH`: it is block-diagonal for the juxtaposition;
* `liftH_frame`, `coneLin_rowLin_heq`, `liftH_smul`: its frame is the block sum of the factor's frame and the identity,
  and it acts as the factor's block action on the first blocks and trivially on the second;
* **`zRelP_tens_block_left`**: the tensor of a block-diagonal move with any point is a block-diagonal move of the
  juxtaposition (`ZRelP.block`).
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite
open StableAdams.SimplicialSpaceRealization (MCone)

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {n n' M M' : ℕ}

theorem epsP_val {N : ℕ} (c : CompP N) (p : Σ b : Fin (c.1 + 1), Fin (c.2.1 b + 1)) :
    ((epsP c p : Fin (N + 1)) : ℕ) = offN c.1 c.2.1 p.1 + (p.2 : ℕ) := by
  show (((cIdx c.1 c.2.1).symm p : Fin _) : ℕ) = _
  exact cIdx_symm_val c.2.1 p

/-- The coordinate identification of a juxtaposition, with the block-sum codomain. -/
def epsT (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M') :
    Lam (fun b => appE n e e' b + 1) ≃ Fin (M + 1 + (M' + 1)) :=
  epsP (compTens (⟨n, e, hM⟩ : CompP M) (⟨n', e', hM'⟩ : CompP M'))

theorem epsT_val (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M')
    (p : Lam (fun b => appE n e e' b + 1)) :
    ((epsT e e' hM hM' p : Fin (M + 1 + (M' + 1))) : ℕ) = offN (n' + n + 1) (appE n e e') p.1 + (p.2 : ℕ) :=
  cIdx_symm_val (appE n e e') p

theorem epsP_app_left (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M')
    (b : Fin (n + 1)) (k : Fin (appE n e e' ((appCast n n').symm (Fin.castAdd (n' + 1) b)) + 1)) :
    epsT e e' hM hM' ⟨(appCast n n').symm (Fin.castAdd (n' + 1) b), k⟩ =
      Fin.castAdd (M' + 1) (epsP (⟨n, e, hM⟩ : CompP M) ⟨b, Fin.cast (appDimL' e e' b).symm k⟩) := by
  apply Fin.ext
  rw [epsT_val, Fin.val_castAdd, epsP_val]
  show offN (n' + n + 1) (appE n e e') ((appCast n n').symm (Fin.castAdd (n' + 1) b)) + _ = _
  rw [offN_app_left]
  rfl

theorem epsP_app_right (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M')
    (b : Fin (n' + 1)) (k : Fin (appE n e e' ((appCast n n').symm (Fin.natAdd (n + 1) b)) + 1)) :
    epsT e e' hM hM' ⟨(appCast n n').symm (Fin.natAdd (n + 1) b), k⟩ =
      Fin.natAdd (M + 1) (epsP (⟨n', e', hM'⟩ : CompP M') ⟨b, Fin.cast (appDimR' e e' b).symm k⟩) := by
  apply Fin.ext
  rw [epsT_val, Fin.val_natAdd, epsP_val]
  show offN (n' + n + 1) (appE n e e') ((appCast n n').symm (Fin.natAdd (n + 1) b)) + _ = _
  rw [offN_app_right, hM]
  show M + 1 + offN n' e' b + (k : ℕ) = M + 1 + (offN n' e' b + (k : ℕ))
  omega

theorem bMat_ll {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ) (i j : Fin a) :
    StableAdams.AlgebraicPermutativeCategories.blockMat A B (Fin.castAdd b i) (Fin.castAdd b j) = A i j := by
  simp [StableAdams.AlgebraicPermutativeCategories.blockMat]

theorem bMat_lr {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ) (i : Fin a) (j : Fin b) :
    StableAdams.AlgebraicPermutativeCategories.blockMat A B (Fin.castAdd b i) (Fin.natAdd a j) = 0 := by
  simp [StableAdams.AlgebraicPermutativeCategories.blockMat]

theorem bMat_rl {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ) (i : Fin b) (j : Fin a) :
    StableAdams.AlgebraicPermutativeCategories.blockMat A B (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by
  simp [StableAdams.AlgebraicPermutativeCategories.blockMat]

theorem bMat_rr {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ) (i j : Fin b) :
    StableAdams.AlgebraicPermutativeCategories.blockMat A B (Fin.natAdd a i) (Fin.natAdd a j) = B i j := by
  simp [StableAdams.AlgebraicPermutativeCategories.blockMat]

/-- The lift of a first-factor frame correction to the juxtaposition. -/
def liftH0 (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M')
    (g : GL (Lam (fun b => e b + 1)) ℂ) : GL (Lam (fun b => appE n e e' b + 1)) ℂ :=
  reindexG (epsT e e' hM hM')
    (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (reindexG (epsP (⟨n, e, hM⟩ : CompP M)).symm g, 1))

/-- The frame index of a juxtaposition. -/
abbrev LamA (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) := Lam (fun b => appE n e e' b + 1)

/-- Entries of the lift. -/
theorem liftH0_ll (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M')
    (g : GL (Lam (fun b => e b + 1)) ℂ) (b c : Fin (n + 1))
    (k : Fin (appE n e e' ((appCast n n').symm (Fin.castAdd (n' + 1) b)) + 1))
    (l : Fin (appE n e e' ((appCast n n').symm (Fin.castAdd (n' + 1) c)) + 1)) :
    ((liftH0 e e' hM hM' g : GL (LamA e e') ℂ) : Matrix (LamA e e') (LamA e e') ℂ)
        ⟨(appCast n n').symm (Fin.castAdd (n' + 1) b), k⟩ ⟨(appCast n n').symm (Fin.castAdd (n' + 1) c), l⟩ =
      (g : Matrix (Lam (fun b => e b + 1)) (Lam (fun b => e b + 1)) ℂ) ⟨b, Fin.cast (appDimL' e e' b).symm k⟩
        ⟨c, Fin.cast (appDimL' e e' c).symm l⟩ := by
  show StableAdams.AlgebraicPermutativeCategories.blockMat (((reindexG (epsP (⟨n, e, hM⟩ : CompP M)).symm g : GL (Fin (M + 1)) ℂ)) :
      Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ)
    (1 : Matrix (Fin (M' + 1)) (Fin (M' + 1)) ℂ) (epsT e e' hM hM' _) (epsT e e' hM hM' _) = _
  rw [epsP_app_left, epsP_app_left, bMat_ll]
  show (g : Matrix (Lam (fun b => e b + 1)) (Lam (fun b => e b + 1)) ℂ)
    ((epsP (⟨n, e, hM⟩ : CompP M)).symm (epsP _ _)) ((epsP (⟨n, e, hM⟩ : CompP M)).symm (epsP _ _)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem liftH0_lr (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M')
    (g : GL (Lam (fun b => e b + 1)) ℂ) (b : Fin (n + 1)) (c : Fin (n' + 1))
    (k : Fin (appE n e e' ((appCast n n').symm (Fin.castAdd (n' + 1) b)) + 1))
    (l : Fin (appE n e e' ((appCast n n').symm (Fin.natAdd (n + 1) c)) + 1)) :
    ((liftH0 e e' hM hM' g : GL (LamA e e') ℂ) : Matrix (LamA e e') (LamA e e') ℂ)
        ⟨(appCast n n').symm (Fin.castAdd (n' + 1) b), k⟩ ⟨(appCast n n').symm (Fin.natAdd (n + 1) c), l⟩ = 0 := by
  show StableAdams.AlgebraicPermutativeCategories.blockMat (((reindexG (epsP (⟨n, e, hM⟩ : CompP M)).symm g : GL (Fin (M + 1)) ℂ)) :
      Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ)
    (1 : Matrix (Fin (M' + 1)) (Fin (M' + 1)) ℂ) (epsT e e' hM hM' _) (epsT e e' hM hM' _) = _
  rw [epsP_app_left, epsP_app_right, bMat_lr]

theorem liftH0_rl (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M')
    (g : GL (Lam (fun b => e b + 1)) ℂ) (b : Fin (n' + 1)) (c : Fin (n + 1))
    (k : Fin (appE n e e' ((appCast n n').symm (Fin.natAdd (n + 1) b)) + 1))
    (l : Fin (appE n e e' ((appCast n n').symm (Fin.castAdd (n' + 1) c)) + 1)) :
    ((liftH0 e e' hM hM' g : GL (LamA e e') ℂ) : Matrix (LamA e e') (LamA e e') ℂ)
        ⟨(appCast n n').symm (Fin.natAdd (n + 1) b), k⟩ ⟨(appCast n n').symm (Fin.castAdd (n' + 1) c), l⟩ = 0 := by
  show StableAdams.AlgebraicPermutativeCategories.blockMat (((reindexG (epsP (⟨n, e, hM⟩ : CompP M)).symm g : GL (Fin (M + 1)) ℂ)) :
      Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ)
    (1 : Matrix (Fin (M' + 1)) (Fin (M' + 1)) ℂ) (epsT e e' hM hM' _) (epsT e e' hM hM' _) = _
  rw [epsP_app_right, epsP_app_left, bMat_rl]

theorem liftH0_rr (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M')
    (g : GL (Lam (fun b => e b + 1)) ℂ) (b c : Fin (n' + 1))
    (k : Fin (appE n e e' ((appCast n n').symm (Fin.natAdd (n + 1) b)) + 1))
    (l : Fin (appE n e e' ((appCast n n').symm (Fin.natAdd (n + 1) c)) + 1)) :
    ((liftH0 e e' hM hM' g : GL (LamA e e') ℂ) : Matrix (LamA e e') (LamA e e') ℂ)
        ⟨(appCast n n').symm (Fin.natAdd (n + 1) b), k⟩ ⟨(appCast n n').symm (Fin.natAdd (n + 1) c), l⟩ =
      (1 : Matrix (Lam (fun b => e' b + 1)) (Lam (fun b => e' b + 1)) ℂ) ⟨b, Fin.cast (appDimR' e e' b).symm k⟩
        ⟨c, Fin.cast (appDimR' e e' c).symm l⟩ := by
  show StableAdams.AlgebraicPermutativeCategories.blockMat (((reindexG (epsP (⟨n, e, hM⟩ : CompP M)).symm g : GL (Fin (M + 1)) ℂ)) :
      Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ)
    (1 : Matrix (Fin (M' + 1)) (Fin (M' + 1)) ℂ) (epsT e e' hM hM' _) (epsT e e' hM hM' _) = _
  rw [epsP_app_right, epsP_app_right, bMat_rr]
  simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

theorem blkPat_liftH0 (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M')
    (g : GL (Lam (fun b => e b + 1)) ℂ) (hg : blkPatI (fun p : Lam (fun b => e b + 1) => p.1) (g : Matrix _ _ ℂ)) :
    blkPatI (fun p : LamA e e' => p.1) ((liftH0 e e' hM hM' g : GL (LamA e e') ℂ) : Matrix (LamA e e') (LamA e e') ℂ) := by
  rintro ⟨B, k⟩ ⟨C, l⟩ hBC
  simp only at hBC
  obtain ⟨K, rfl⟩ := (appCast n n').symm.surjective B
  obtain ⟨L, rfl⟩ := (appCast n n').symm.surjective C
  induction K using Fin.addCases with
  | left b =>
    induction L using Fin.addCases with
    | left c =>
      rw [liftH0_ll]
      exact hg _ _ fun h => hBC (by rw [show b = c from h])
    | right c => exact liftH0_lr e e' hM hM' g b c k l
  | right b =>
    induction L using Fin.addCases with
    | left c => exact liftH0_rl e e' hM hM' g b c k l
    | right c =>
      rw [liftH0_rr, Matrix.one_apply_ne]
      intro h
      exact hBC (by rw [(Sigma.mk.inj_iff.1 h).1])

theorem reindexG_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (ε : ι ≃ κ) :
    reindexG ε (1 : GL κ ℂ) = 1 := by
  ext : 1
  exact Matrix.submatrix_one_equiv ε

theorem liftH0_mul (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M')
    (g g' : GL (Lam (fun b => e b + 1)) ℂ) :
    liftH0 e e' hM hM' (g * g') = liftH0 e e' hM hM' g * liftH0 e e' hM hM' g' := by
  unfold liftH0
  rw [reindexG_mul (epsP (⟨n, e, hM⟩ : CompP M)).symm g g', ← reindexG_mul (epsT e e' hM hM'), ← map_mul,
    Prod.mk_mul_mk, mul_one]

theorem liftH0_one (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M') :
    liftH0 e e' hM hM' 1 = 1 := by
  unfold liftH0
  rw [reindexG_one]
  show reindexG (epsT e e' hM hM') (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) 1) = 1
  rw [map_one, reindexG_one]

theorem liftH0_inv (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M')
    (g : GL (Lam (fun b => e b + 1)) ℂ) : liftH0 e e' hM hM' g⁻¹ = (liftH0 e e' hM hM' g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← liftH0_mul, inv_mul_cancel, liftH0_one])

/-- **The lift is block-diagonal for the juxtaposition.** -/
def liftH (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M')
    (h : blockH (fun b => e b + 1)) : blockH (fun b => appE n e e' b + 1) :=
  ⟨liftH0 e e' hM hM' h, blkPat_liftH0 e e' hM hM' h h.2.1, by
    rw [← liftH0_inv]
    exact blkPat_liftH0 e e' hM hM' _ h.2.2⟩

/-- **The frame of the lift is the block sum of the factor's frame and the identity.** -/
theorem liftH_frame (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M')
    (g : GL (Lam (fun b => e b + 1)) ℂ) :
    reindexG (epsT e e' hM hM').symm (liftH0 e e' hM hM' g) =
      StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (reindexG (epsP (⟨n, e, hM⟩ : CompP M)).symm g, 1) := by
  ext : 1
  show ((_ : Matrix _ _ ℂ).submatrix _ _).submatrix _ _ = _
  rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]

theorem coneLin_rowLin_heq {k₁ k₂ : ℕ} (hk : k₁ = k₂) (g₁ : GL (Fin k₁) ℂ) (g₂ : GL (Fin k₂) ℂ)
    (hg : ∀ i j, (g₁ : Matrix (Fin k₁) (Fin k₁) ℂ) i j = (g₂ : Matrix (Fin k₂) (Fin k₂) ℂ) (Fin.cast hk i) (Fin.cast hk j))
    {y₁ : MCone (iota k₁)} {y₂ : MCone (iota k₂)} (hy : HEq y₁ y₂) :
    HEq (coneLin (rowLin g₁) y₁) (coneLin (rowLin g₂) y₂) := by
  subst hk
  have : g₁ = g₂ := Units.ext (Matrix.ext fun i j => hg i j)
  subst this
  cases hy
  rfl

/-- **The lift acts as the factor's block action on the first blocks and trivially on the second.** -/
theorem liftH_smul (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M')
    (h : blockH (fun b => e b + 1)) (x : BStr fun b => e b + 1) (x' : BStr fun b => e' b + 1) :
    (op (projHom _ (liftH e e' hM hM' h)) : (BGL (fun b => appE n e e' b + 1))ᵐᵒᵖ) • appStr n e e' x x' =
      appStr n e e' ((op (projHom _ h) : (BGL (fun b => e b + 1))ᵐᵒᵖ) • x) x' := by
  funext B
  obtain ⟨K, rfl⟩ := (appCast n n').symm.surjective B
  induction K using Fin.addCases with
  | left b =>
    refine eq_of_heq ?_
    rw [smul_str]
    refine (coneLin_rowLin_heq (appDimL' e e' b).symm _ (projHom _ h b) (fun i j => ?_)
      (appStr_left n e e' x x' b)).trans ?_
    · exact liftH0_ll e e' hM hM' h b b i j
    · exact (appStr_left n e e' ((op (projHom _ h) : (BGL (fun b => e b + 1))ᵐᵒᵖ) • x) x' b).symm
  | right b =>
    refine eq_of_heq ?_
    rw [smul_str]
    refine (coneLin_rowLin_heq (appDimR' e e' b).symm _ (1 : GL (Fin (e' b + 1)) ℂ) (fun i j => ?_)
      (appStr_right n e e' x x' b)).trans ?_
    · refine (liftH0_rr e e' hM hM' h b b i j).trans ?_
      exact congrFun (congrFun (StableAdams.ArithmeticFractureSquare.Coherent.blockMat_one (fun b => e' b + 1) b) _) _
    · rw [rowLin_one, coneLin_refl]
      exact (appStr_right n e e' ((op (projHom _ h) : (BGL (fun b => e b + 1))ᵐᵒᵖ) • x) x' b).symm

/-- **The tensor respects the block-diagonal move in its first factor.** -/
theorem zRelP_tens_block_left (c : CompP M) (u : GL (Fin (M + 1)) ℂ) (h : blockH (fun b => c.2.1 b + 1))
    (x : BStr (fun b => c.2.1 b + 1)) (s : Par (c.1 + 1)) (p' : PreP M') :
    ZRelP (M + 1 + M') (preTens ⟨c, ((u * reindexG (epsP c).symm (h : GL (Lam (fun b => c.2.1 b + 1)) ℂ),
        (op (projHom _ h) : (BGL (fun b => c.2.1 b + 1))ᵐᵒᵖ) • x), s)⟩ p') (preTens ⟨c, ((u, x), s)⟩ p') := by
  obtain ⟨n, e, hM⟩ := c
  obtain ⟨⟨n', e', hM'⟩, ⟨⟨u', x'⟩, s'⟩⟩ := p'
  have hbig := ZRelP.block (compTens (⟨n, e, hM⟩ : CompP M) (⟨n', e', hM'⟩ : CompP M'))
    (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u')) (liftH e e' hM hM' h) (appStr n e e' x x')
    (parTens s s')
  have hF : StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1)
      (u * reindexG (epsP (⟨n, e, hM⟩ : CompP M)).symm (h : GL (Lam (fun b => e b + 1)) ℂ), u') =
      StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u') *
        reindexG (epsT e e' hM hM').symm ((liftH e e' hM hM' h : blockH _) : GL (LamA e e') ℂ) := by
    show _ = _ * reindexG _ (liftH0 e e' hM hM' h)
    rw [liftH_frame, ← map_mul, Prod.mk_mul_mk, mul_one]
  have hL : preTens (⟨⟨n, e, hM⟩, ((u * reindexG (epsP (⟨n, e, hM⟩ : CompP M)).symm (h : GL (Lam (fun b => e b + 1)) ℂ),
      (op (projHom _ h) : (BGL (fun b => e b + 1))ᵐᵒᵖ) • x), s)⟩ : PreP M) (⟨⟨n', e', hM'⟩, ((u', x'), s')⟩ : PreP M') =
      ⟨compTens (⟨n, e, hM⟩ : CompP M) (⟨n', e', hM'⟩ : CompP M'),
        ((StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u') *
          reindexG (epsT e e' hM hM').symm ((liftH e e' hM hM' h : blockH _) : GL (LamA e e') ℂ),
          (op (projHom _ (liftH e e' hM hM' h)) : (BGL (fun b => appE n e e' b + 1))ᵐᵒᵖ) • appStr n e e' x x'),
          parTens s s')⟩ := by
    show (⟨compTens (⟨n, e, hM⟩ : CompP M) (⟨n', e', hM'⟩ : CompP M'),
      ((StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1)
        (u * reindexG (epsP (⟨n, e, hM⟩ : CompP M)).symm (h : GL (Lam (fun b => e b + 1)) ℂ), u'),
        appStr n e e' ((op (projHom _ h) : (BGL (fun b => e b + 1))ᵐᵒᵖ) • x) x'), parTens s s')⟩ : PreP (M + 1 + M')) = _
    rw [hF, liftH_smul]
  rw [hL]
  exact hbig

end StableAdams.ArithmeticFractureSquare.Coherent
