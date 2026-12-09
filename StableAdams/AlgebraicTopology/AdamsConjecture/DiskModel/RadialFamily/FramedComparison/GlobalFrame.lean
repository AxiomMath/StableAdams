module

public import Mathlib.Data.Matrix.PEquiv
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.CubeFamily.FusionReindexing
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.FramedComparison.BlockFamily
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.FramedComparison.CubeFamily
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `N`-framed cube comparison map: global frames in `GL_N`

All block strings of total dimension `N` share one frame group `GL_N(ℂ)`: a string of dims `d` is compared through a
fixed coordinate identification `ε : Λ_d ≃ Fin N`. Then the global `GL_N` acts on the left, the block-diagonal group
of the string acts on the right (through `ε`), and fusion acts on the right by a permutation matrix — so all three
commute, as required for the GL-side face-fusion object.

* `trInvN`, `trInvN_mul`, `continuous_trInvN`: the inverse transpose on `GL_N`;
* `reindexG`, `reindexG_mul`, `continuous_reindexG`: transport of frames along an index equivalence;
* `permGL`, **`trInvN_permGL_mulVec`**: permutation matrices in `GL_N`, whose inverse transpose acts by
  precomposition;
* `reVec`: the coordinate homeomorphism `ℂ^Λ ≃ ℂ^N`;
* **`bN`**, **`continuous_bN`**: the `N`-framed cube comparison `(u, x, s) ↦ (u⁻¹)ᵀ · (flat (cubeF (x, s)) ∘ ε⁻¹)`,
  jointly continuous in frame, blocks and cube parameter;
* **`bN_frame`**: strict left `GL_N`-equivariance;
* **`bN_block`**: invariance under the block-diagonal group of the string acting on the right through `ε`;
* **`bN_fuse`**: the fusion relation — any fusion of cube families along `ζ : Λ' ≃ Λ` is realized
  by right multiplication of the frame by the permutation matrix of `ε⁻¹ ≫ ζ⁻¹ ≫ ε'`, with equal comparison values.
-/

open Topology MulOpposite Matrix unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

section general

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The inverse transpose on a general linear group. -/
def trInvN (u : GL κ ℂ) : GL κ ℂ where
  val := ((u⁻¹ : GL κ ℂ) : Matrix κ κ ℂ)ᵀ
  inv := (u : Matrix κ κ ℂ)ᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

theorem trInvN_mul (u v : GL κ ℂ) : trInvN (u * v) = trInvN u * trInvN v := by
  ext : 1
  show ((((u * v)⁻¹ : GL κ ℂ) : Matrix κ κ ℂ))ᵀ =
    ((u⁻¹ : GL κ ℂ) : Matrix κ κ ℂ)ᵀ * ((v⁻¹ : GL κ ℂ) : Matrix κ κ ℂ)ᵀ
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

theorem continuous_trInvN : Continuous (trInvN (κ := κ)) :=
  Units.continuous_iff.2 ⟨(Units.continuous_val.comp continuous_inv).matrix_transpose,
    Units.continuous_val.matrix_transpose⟩

/-- Transport of frames along an index equivalence. -/
def reindexG (ε : ι ≃ κ) (u : GL κ ℂ) : GL ι ℂ where
  val := (u : Matrix κ κ ℂ).submatrix ε ε
  inv := ((u⁻¹ : GL κ ℂ) : Matrix κ κ ℂ).submatrix ε ε
  val_inv := by rw [Matrix.submatrix_mul_equiv, Units.mul_inv, Matrix.submatrix_one_equiv]
  inv_val := by rw [Matrix.submatrix_mul_equiv, Units.inv_mul, Matrix.submatrix_one_equiv]

theorem reindexG_mul (ε : ι ≃ κ) (u v : GL κ ℂ) : reindexG ε (u * v) = reindexG ε u * reindexG ε v := by
  ext : 1
  show ((u * v : GL κ ℂ) : Matrix κ κ ℂ).submatrix ε ε =
    (u : Matrix κ κ ℂ).submatrix ε ε * (v : Matrix κ κ ℂ).submatrix ε ε
  rw [Units.val_mul, Matrix.submatrix_mul_equiv]

theorem continuous_reindexG (ε : ι ≃ κ) : Continuous (reindexG ε) :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_submatrix _ _,
    (Units.continuous_val.comp continuous_inv).matrix_submatrix _ _⟩

theorem trInvN_reindexG (ε : ι ≃ κ) (u : GL κ ℂ) :
    ((trInvN (reindexG ε u) : GL ι ℂ) : Matrix ι ι ℂ) = ((trInvN u : GL κ ℂ) : Matrix κ κ ℂ).submatrix ε ε := by
  show (((u⁻¹ : GL κ ℂ) : Matrix κ κ ℂ).submatrix ε ε)ᵀ = _
  rw [Matrix.transpose_submatrix]
  rfl

/-- The permutation matrix of `π` in `GL`. -/
def permGL (π : κ ≃ κ) : GL κ ℂ where
  val := π.toPEquiv.toMatrix
  inv := π.symm.toPEquiv.toMatrix
  val_inv := by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl,
    PEquiv.toMatrix_refl]
  inv_val := by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl,
    PEquiv.toMatrix_refl]

/-- **The inverse transpose of a permutation matrix acts by precomposition.** -/
theorem trInvN_permGL_mulVec (π : κ ≃ κ) (g : κ → ℂ) :
    ((trInvN (permGL π) : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ g = g ∘ π := by
  show (π.symm.toPEquiv.toMatrix : Matrix κ κ ℂ)ᵀ *ᵥ g = g ∘ π
  rw [← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, Equiv.symm_symm, PEquiv.toMatrix_toPEquiv_mulVec]

/-- The coordinate homeomorphism along an index equivalence. -/
def reVec (ε : ι ≃ κ) : (ι → ℂ) ≃ₜ (κ → ℂ) where
  toFun v := v ∘ ε.symm
  invFun w := w ∘ ε
  left_inv v := by funext i; simp
  right_inv w := by funext k; simp
  continuous_toFun := continuous_pi fun k => continuous_apply _
  continuous_invFun := continuous_pi fun i => continuous_apply _

end general

variable {N n n' : ℕ} {d : Fin n → ℕ} {d' : Fin n' → ℕ} (ε : Lam d ≃ Fin N)

/-- **The `N`-framed cube comparison map.** -/
def bN (s : Par n) (p : GL (Fin N) ℂ × BStr d) : OnePoint (Fin N → ℂ) :=
  compactAct (trInvN p.1) ((reVec ε).onePointCongr ((flatH d).onePointCongr (cubeF d (p.2, s))))

/-- **Joint continuity in frame, blocks and cube parameter.** -/
theorem continuous_bN : Continuous fun q : (GL (Fin N) ℂ × BStr d) × Par n => bN ε q.2 q.1 :=
  Continuous.compactAct (continuous_trInvN.comp (continuous_fst.comp continuous_fst))
    ((reVec ε).onePointCongr.continuous.comp ((flatH d).onePointCongr.continuous.comp
      ((continuous_cubeF d).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))

/-- **Strict left `GL_N`-equivariance.** -/
theorem bN_frame (s : Par n) (g u : GL (Fin N) ℂ) (x : BStr d) :
    bN ε s (g * u, x) = compactAct (trInvN g) (bN ε s (u, x)) := by
  unfold bN
  rw [trInvN_mul, compactAct_mul]

/-- **Invariance under the block-diagonal group acting on the right through `ε`.** -/
theorem bN_block (s : Par n) (u : GL (Fin N) ℂ) (h : blockH d) (x : BStr d) :
    bN ε s (u * reindexG ε.symm (h : GL (Lam d) ℂ), (op (projHom d h) : (BGL d)ᵐᵒᵖ) • x) = bN ε s (u, x) := by
  unfold bN
  rw [cubeF_smul d s, trInvN_mul, compactAct_mul]
  congr 1
  induction cubeF d (x, s) using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show (((trInvN (reindexG ε.symm (h : GL (Lam d) ℂ)) : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ
        (flatH d (fun b => rowLin (projHom d h b) (w b)) ∘ ε.symm) : OnePoint (Fin N → ℂ)) =
      ((flatH d w ∘ ε.symm : Fin N → ℂ) : OnePoint (Fin N → ℂ))
    rw [trInvN_reindexG, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, flatH_rowLin, Matrix.mulVec_mulVec]
    have e : ((trInvN (h : GL (Lam d) ℂ) : GL (Lam d) ℂ) : Matrix (Lam d) (Lam d) ℂ) *
        (((h : GL (Lam d) ℂ) : Matrix (Lam d) (Lam d) ℂ))ᵀ = 1 := by
      show ((((h : GL (Lam d) ℂ)⁻¹ : GL (Lam d) ℂ) : Matrix (Lam d) (Lam d) ℂ))ᵀ *
        (((h : GL (Lam d) ℂ) : Matrix (Lam d) (Lam d) ℂ))ᵀ = 1
      rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
    rw [e, Matrix.one_mulVec]

/-- **The fusion relation for `N`-frames**: right multiplication of the frame by a permutation matrix. -/
theorem bN_fuse (ε' : Lam d' ≃ Fin N) (ζ : Lam d' ≃ Lam d) (s : Par n) (s' : Par n') (x : BStr d) (x' : BStr d')
    (h : OnePoint.map (fuseVec ζ) (cubeF d (x, s)) = cubeF d' (x', s')) (u : GL (Fin N) ℂ) :
    bN ε' s' (u * permGL (ε.symm.trans (ζ.symm.trans ε')), x') = bN ε s (u, x) := by
  unfold bN
  rw [trInvN_mul, compactAct_mul]
  congr 1
  rw [← h]
  induction cubeF d (x, s) using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show (((trInvN (permGL (ε.symm.trans (ζ.symm.trans ε'))) : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ
        (flatH d' (fuseVec ζ w) ∘ ε'.symm) : OnePoint (Fin N → ℂ)) =
      ((flatH d w ∘ ε.symm : Fin N → ℂ) : OnePoint (Fin N → ℂ))
    rw [trInvN_permGL_mulVec]
    congr 1
    funext k
    show w (ζ (ε'.symm (ε' (ζ.symm (ε.symm k))))).1 (ζ (ε'.symm (ε' (ζ.symm (ε.symm k))))).2 =
      w (ε.symm k).1 (ε.symm k).2
    have hk : ζ (ε'.symm (ε' (ζ.symm (ε.symm k)))) = ε.symm k := by
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rw [hk]

end StableAdams.ArithmeticFractureSquare.Coherent
