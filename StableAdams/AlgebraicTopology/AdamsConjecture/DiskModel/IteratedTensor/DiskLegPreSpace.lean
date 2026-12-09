module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.BlockStringTensor
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.FramedComparison.Fusion
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.FramedComparison.GlobalFrame
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The GL-side leg `a` on the positive-composition pre-space

* `coneLin_rowLin`: the blockwise row action on cone points is the realized linear cone map `mcLin`;
* `cIdx`: the concatenation coordinates `Fin (gradeN + 1) ≃ Λ` (`concatIdx_bijective`);
* **`glPt_tGN_block`**: on complex points, the iterated label tensor of the diagonal blocks of a block-diagonal frame
  `h` is `h` itself, reindexed along the concatenation coordinates;
* `CompP N`, `epsP`, **`PreP N`**: positive block compositions of `N` (blocks of dims `e b + 1`) with the concatenation
  coordinate identification, and the pre-space of `N`-framed strings with cube parameters over them;
* `castXr`, `castXr_actR`: grade transport of realized objects;
* `aLab`, **`aPre`**: the leg `a` — the realized right action of the frame label on the actual iterated `𝒟` tensor of
  the blocks (`aStr`);
* **`aPre_frame`**: strict equivariance for the left `GL_N` action on frames;
* **`aPre_block`**: invariance under the block-diagonal group of the string (right on frames, blockwise on blocks).
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates unitInterval
  Matrix MulOpposite

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

theorem coneLin_rowLin {k : ℕ} (g : GL (Fin k) ℂ) (x : StableAdams.SimplicialSpaceRealization.MCone (iota k)) :
    coneLin (rowLin g) x = mcLin g x := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep x
  rcases y with _ | c | ⟨u, τ⟩ <;> rfl

/-- The concatenation coordinates. -/
def cIdx (n : ℕ) (e : Fin (n + 1) → ℕ) : Fin (gradeN n e + 1) ≃ Lam (fun b => e b + 1) :=
  Equiv.ofBijective (concatIdx n e) (concatIdx_bijective n e)

theorem reindexG_reindexG {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] (ε₁ : ι ≃ κ) (ε₂ : κ ≃ μ) (u : GL μ ℂ) :
    reindexG ε₁ (reindexG ε₂ u) = reindexG (ε₁.trans ε₂) u := Units.ext rfl

theorem reindexG_inv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (ε : ι ≃ κ)
    (u : GL κ ℂ) : reindexG ε u⁻¹ = (reindexG ε u)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← reindexG_mul, inv_mul_cancel]
  exact Units.ext (by
    show (1 : Matrix κ κ ℂ).submatrix ε ε = 1
    exact Matrix.submatrix_one_equiv ε)

/-- **The iterated label tensor of the diagonal blocks of a block-diagonal frame is the frame.** -/
theorem glPt_tGN_block (n : ℕ) (e : Fin (n + 1) → ℕ) (h : blockH (fun b => e b + 1)) :
    glPtMulEquiv (gradeN n e + 1) (tGN n e fun b => (glPtMulEquiv (e b + 1)).symm (projHom _ h b)) =
      reindexG (cIdx n e) (h : GL (Lam (fun b => e b + 1)) ℂ) := by
  have blk : ∀ (w : ∀ b, Fin (e b + 1) → ℂ) (p : Lam (fun b => e b + 1)),
      vecMul (fun q : Lam (fun b => e b + 1) => w q.1 q.2)
        ((h : GL (Lam (fun b => e b + 1)) ℂ) : Matrix (Lam (fun b => e b + 1)) (Lam (fun b => e b + 1)) ℂ) p =
      vecMul (w p.1) ((projHom _ h p.1 : GL (Fin (e p.1 + 1)) ℂ) : Matrix (Fin (e p.1 + 1)) (Fin (e p.1 + 1)) ℂ) p.2 := by
    intro w p
    obtain ⟨b₀, j₀⟩ := p
    simp only [Matrix.vecMul, dotProduct]
    rw [Fintype.sum_sigma, Finset.sum_eq_single b₀]
    · rfl
    · intro c _ hc
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [h.2.1 ⟨c, k⟩ ⟨b₀, j₀⟩ hc, mul_zero]
    · intro hb; exact absurd (Finset.mem_univ b₀) hb
  have key : ∀ v : Fin (gradeN n e + 1) → ℂ,
      vecMul v ((glPtMulEquiv (gradeN n e + 1) (tGN n e fun b => (glPtMulEquiv (e b + 1)).symm (projHom _ h b)) :
        GL (Fin (gradeN n e + 1)) ℂ) : Matrix (Fin (gradeN n e + 1)) (Fin (gradeN n e + 1)) ℂ) =
      vecMul v ((reindexG (cIdx n e) (h : GL (Lam (fun b => e b + 1)) ℂ) : GL (Fin (gradeN n e + 1)) ℂ) :
        Matrix (Fin (gradeN n e + 1)) (Fin (gradeN n e + 1)) ℂ) := by
    intro v
    set w : ∀ b, Fin (e b + 1) → ℂ := fun b k => v ((cIdx n e).symm ⟨b, k⟩) with hw
    have hv : concatN n e w = v := funext fun k => by
      rw [concatN_apply]
      show v ((cIdx n e).symm (cIdx n e k)) = v k
      rw [Equiv.symm_apply_apply]
    rw [← hv]
    refine (concatN_vecMul n e w _).trans ?_
    simp only [MulEquiv.apply_symm_apply]
    funext k
    rw [concatN_apply]
    show _ = vecMul (concatN n e w) (((h : GL (Lam (fun b => e b + 1)) ℂ) : Matrix _ _ ℂ).submatrix (cIdx n e)
      (cIdx n e)) k
    rw [Matrix.submatrix_vecMul_equiv]
    have hf : (concatN n e w ∘ (cIdx n e).symm) = fun q : Lam (fun b => e b + 1) => w q.1 q.2 := by
      funext q
      show concatN n e w ((cIdx n e).symm q) = w q.1 q.2
      rw [concatN_apply]
      show w (cIdx n e ((cIdx n e).symm q)).1 (cIdx n e ((cIdx n e).symm q)).2 = w q.1 q.2
      rw [Equiv.apply_symm_apply]
    rw [hf]
    exact (blk w (cIdx n e k)).symm
  apply Units.ext
  ext i j
  have := congrFun (key (Pi.single i 1)) j
  rwa [single_one_vecMul, single_one_vecMul] at this

/-- Positive block compositions of `M + 1` (blocks of dims `e b + 1`, `gradeN n e = M`). -/
abbrev CompP (M : ℕ) := Σ n : ℕ, {e : Fin (n + 1) → ℕ // gradeN n e = M}

/-- The concatenation coordinate identification of a positive composition. -/
def epsP {M : ℕ} (c : CompP M) : Lam (fun b => c.2.1 b + 1) ≃ Fin (M + 1) :=
  (cIdx c.1 c.2.1).symm.trans (finCongr (congrArg (· + 1) c.2.2))

/-- **The positive-composition pre-space** (total dimension `M + 1`). -/
abbrev PreP (M : ℕ) := Σ c : CompP M, (GL (Fin (M + 1)) ℂ × BStr (fun b => c.2.1 b + 1)) × Par (c.1 + 1)

/-- Grade transport of realized `(𝒟, GL)` objects. -/
def castXr {k M : ℕ} (h : k = M) : dglBlock.Xr (k + 1) → dglBlock.Xr (M + 1) :=
  cast (congrArg (fun j => dglBlock.Xr (j + 1)) h)

theorem castXr_actR {k M : ℕ} (h : k = M) (x : dglBlock.Xr (k + 1)) (g : GL (Fin (M + 1)) ℂ) :
    castXr h (dglBlock.actR (k + 1) x ((glPtMulEquiv (k + 1)).symm (reindexG (finCongr (congrArg (· + 1) h)) g))) =
      dglBlock.actR (M + 1) (castXr h x) ((glPtMulEquiv (M + 1)).symm g) := by
  subst h
  rfl

variable {M : ℕ}

/-- The frame label. -/
def aLab (c : CompP M) (u : GL (Fin (M + 1)) ℂ) : PDGL.GP (gradeN c.1 c.2.1 + 1) :=
  (glPtMulEquiv _).symm (reindexG (finCongr (congrArg (· + 1) c.2.2)) u⁻¹)

/-- **The leg `a` on the pre-space**: the frame label acting on the actual iterated tensor of the blocks. -/
def aPre (p : PreP M) : dglBlock.Xr (M + 1) :=
  castXr p.1.2.2 (dglBlock.actR _ (aStr p.1.1 p.1.2.1 p.2.1.2) (aLab p.1 p.2.1.1))

/-- **Strict `GL_{M+1}`-equivariance of the leg `a`.** -/
theorem aPre_frame (c : CompP M) (g u : GL (Fin (M + 1)) ℂ) (x : BStr (fun b => c.2.1 b + 1))
    (s : Par (c.1 + 1)) :
    aPre ⟨c, ((g * u, x), s)⟩ = dglBlock.actR (M + 1) (aPre ⟨c, ((u, x), s)⟩) ((glPtMulEquiv (M + 1)).symm g⁻¹) := by
  unfold aPre aLab
  dsimp only
  rw [_root_.mul_inv_rev, reindexG_mul]
  erw [map_mul, BlockPres.actR_mul]
  exact castXr_actR c.2.2 _ g⁻¹

/-- **Invariance of the leg `a` under the block-diagonal group of the string.** -/
theorem aPre_block (c : CompP M) (u : GL (Fin (M + 1)) ℂ) (h : blockH (fun b => c.2.1 b + 1))
    (x : BStr (fun b => c.2.1 b + 1)) (s : Par (c.1 + 1)) :
    aPre ⟨c, ((u * reindexG (epsP c).symm (h : GL (Lam (fun b => c.2.1 b + 1)) ℂ),
      (op (projHom _ h) : (BGL (fun b => c.2.1 b + 1))ᵐᵒᵖ) • x), s)⟩ = aPre ⟨c, ((u, x), s)⟩ := by
  obtain ⟨n, e, hM⟩ := c
  have hx : ((op (projHom _ h) : (BGL (fun b => e b + 1))ᵐᵒᵖ) • x) =
      fun b => mcLin (projHom _ h b) (x b) := funext fun b => coneLin_rowLin _ _
  have he : (finCongr (congrArg (· + 1) hM)).trans (epsP (⟨n, e, hM⟩ : CompP M)).symm = cIdx n e := by
    refine Equiv.ext fun k => ?_
    show cIdx n e ((finCongr (congrArg (· + 1) hM)).symm (finCongr (congrArg (· + 1) hM) k)) = cIdx n e k
    rw [Equiv.symm_apply_apply]
  have hlab : (tGN n e fun b => (glPtMulEquiv (e b + 1)).symm (projHom _ h b)) *
      aLab (⟨n, e, hM⟩ : CompP M) (u * reindexG (epsP (⟨n, e, hM⟩ : CompP M)).symm
        (h : GL (Lam (fun b => e b + 1)) ℂ)) = aLab (⟨n, e, hM⟩ : CompP M) u := by
    apply (glPtMulEquiv (gradeN n e + 1)).injective
    unfold aLab
    erw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, glPt_tGN_block]
    rw [_root_.mul_inv_rev, reindexG_mul, reindexG_inv, reindexG_reindexG, he, ← mul_assoc, mul_inv_cancel, one_mul]
  have hin : dglBlock.actR _ (aStr n e ((op (projHom _ h) : (BGL (fun b => e b + 1))ᵐᵒᵖ) • x))
      (aLab (⟨n, e, hM⟩ : CompP M) (u * reindexG (epsP (⟨n, e, hM⟩ : CompP M)).symm
        (h : GL (Lam (fun b => e b + 1)) ℂ))) =
      dglBlock.actR _ (aStr n e x) (aLab (⟨n, e, hM⟩ : CompP M) u) := by
    rw [hx, aStr_act, ← BlockPres.actR_mul, hlab]
  exact congrArg (castXr hM) hin

end StableAdams.ArithmeticFractureSquare.Coherent
