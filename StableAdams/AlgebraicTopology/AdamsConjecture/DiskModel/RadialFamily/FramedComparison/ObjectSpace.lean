module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockDiagonalAction
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.MappingConeSeparation
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The block-diagonal subgroup of `GL_Λ` and its action on block strings

Frames are indexed by `Λ = Σ_b Fin (d b)` (no flattening), blocks are the fibres of `Sigma.fst`.

* `blkPatI`, **`blockGLI`**, **`isClosed_blockGLI`**: the closed block-diagonal subgroup of `GL_Λ(ℂ)` (any finite index);
* `blockMat`, `blockMat_mul`, `blockMat_one`, **`projHom`**, **`continuous_projHom`**: extraction of the diagonal blocks
  is a continuous group homomorphism `blockGLI → ∏_b GL_{d_b}(ℂ)`;
* the induced action of `(blockGLI)ᵐᵒᵖ` on block strings (through `projHom` and `strAct`), jointly continuous;
* `t2_blockCone`: the block cones `M(ι_{d_b})` are Hausdorff (`t2Space_mcone`).
-/

open Topology MulOpposite Matrix

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

section general

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] (blk : ι → β)

/-- No entries between different blocks (any finite index). -/
def blkPatI (M : Matrix ι ι ℂ) : Prop := ∀ i j, blk i ≠ blk j → M i j = 0

omit [DecidableEq ι] in
lemma blkPatI_mul {M M' : Matrix ι ι ℂ} (h : blkPatI blk M) (h' : blkPatI blk M') : blkPatI blk (M * M') := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : blk i = blk k
  · rw [h' k j (hk ▸ hij), mul_zero]
  · rw [h i k hk, zero_mul]

omit [Fintype ι] in
lemma blkPatI_one : blkPatI blk (1 : Matrix ι ι ℂ) := by
  intro i j hij
  rw [Matrix.one_apply_ne]
  rintro rfl
  exact hij rfl

/-- **The block-diagonal subgroup** of `GL_ι(ℂ)`. -/
def blockGLI : Subgroup (GL ι ℂ) where
  carrier := {g | blkPatI blk (g : Matrix ι ι ℂ) ∧ blkPatI blk ((g⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)}
  mul_mem' {g h} hg hh := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact blkPatI_mul blk hg.1 hh.1
    · rw [_root_.mul_inv_rev, Units.val_mul]; exact blkPatI_mul blk hh.2 hg.2
  one_mem' := ⟨blkPatI_one blk, by rw [inv_one]; exact blkPatI_one blk⟩
  inv_mem' {g} hg := ⟨hg.2, by rw [inv_inv]; exact hg.1⟩

theorem isClosed_blockGLI : IsClosed (blockGLI blk : Set (GL ι ℂ)) := by
  have hent : ∀ (f : GL ι ℂ → Matrix ι ι ℂ), Continuous f → IsClosed {g : GL ι ℂ | blkPatI blk (f g)} :=
    fun f hf => by
      have : {g : GL ι ℂ | blkPatI blk (f g)} = ⋂ i, ⋂ j, ⋂ (_ : blk i ≠ blk j), {g | f g i j = 0} := by
        ext g; simp [blkPatI]
      rw [this]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_eq ((continuous_apply j).comp ((continuous_apply i).comp hf)) continuous_const
  exact (hent _ Units.continuous_val).inter (hent _ Units.continuous_coe_inv)

instance blockGLI_closed : IsClosed (blockGLI blk : Set (GL ι ℂ)) := isClosed_blockGLI blk

end general

/-! ### Blocks indexed by `Σ_b Fin (d b)` -/

variable {n : ℕ} (d : Fin n → ℕ)

/-- The frame index `Λ = Σ_b Fin (d b)`. -/
abbrev Lam := Σ b : Fin n, Fin (d b)

/-- The block-diagonal subgroup for the blocks of `Λ`. -/
abbrev blockH := blockGLI (fun p : Lam d => p.1)

/-- The `b`-th diagonal block. -/
def blockMat (M : Matrix (Lam d) (Lam d) ℂ) (b : Fin n) : Matrix (Fin (d b)) (Fin (d b)) ℂ :=
  fun i j => M ⟨b, i⟩ ⟨b, j⟩

lemma blockMat_mul {M M' : Matrix (Lam d) (Lam d) ℂ} (h : blkPatI (fun p : Lam d => p.1) M) (b : Fin n) :
    blockMat d (M * M') b = blockMat d M b * blockMat d M' b := by
  funext i j
  simp only [blockMat, Matrix.mul_apply]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single b]
  · intro c _ hc
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [h ⟨b, i⟩ ⟨c, k⟩ (fun e => hc e.symm), zero_mul]
  · intro hb; exact absurd (Finset.mem_univ b) hb

lemma blockMat_one (b : Fin n) : blockMat d (1 : Matrix (Lam d) (Lam d) ℂ) b = 1 := by
  funext i j
  simp only [blockMat]
  by_cases h : i = j
  · subst h; simp
  · rw [Matrix.one_apply_ne (by intro e; exact h (by cases e; rfl)), Matrix.one_apply_ne h]

/-- The diagonal block of an element of `blockH`, as a unit. -/
def blockUnit (g : blockH d) (b : Fin n) : GL (Fin (d b)) ℂ where
  val := blockMat d (g : GL (Lam d) ℂ) b
  inv := blockMat d (((g : GL (Lam d) ℂ)⁻¹ : GL (Lam d) ℂ)) b
  val_inv := by rw [← blockMat_mul d g.2.1, Units.mul_inv, blockMat_one]
  inv_val := by rw [← blockMat_mul d g.2.2, Units.inv_mul, blockMat_one]

/-- **Diagonal-block extraction as a group homomorphism.** -/
def projHom : blockH d →* BGL d where
  toFun g b := blockUnit d g b
  map_one' := by
    funext b; ext i j
    show blockMat d (1 : Matrix (Lam d) (Lam d) ℂ) b i j = (1 : Matrix (Fin (d b)) (Fin (d b)) ℂ) i j
    rw [blockMat_one]
  map_mul' g h := by
    funext b; ext i j
    show blockMat d ((g : GL (Lam d) ℂ) * (h : GL (Lam d) ℂ) : Matrix (Lam d) (Lam d) ℂ) b i j = _
    rw [blockMat_mul d g.2.1]
    rfl

theorem continuous_projHom : Continuous (projHom d) := by
  have hv : Continuous fun g : blockH d => ((g : GL (Lam d) ℂ) : Matrix (Lam d) (Lam d) ℂ) :=
    (Units.continuous_val (M := Matrix (Lam d) (Lam d) ℂ)).comp continuous_subtype_val
  have hi : Continuous fun g : blockH d => (((g : GL (Lam d) ℂ)⁻¹ : GL (Lam d) ℂ) : Matrix (Lam d) (Lam d) ℂ) :=
    (Units.continuous_coe_inv (M := Matrix (Lam d) (Lam d) ℂ)).comp continuous_subtype_val
  refine continuous_pi fun b => ?_
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (continuous_apply (⟨b, j⟩ : Lam d)).comp ((continuous_apply (⟨b, i⟩ : Lam d)).comp hv)
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (continuous_apply (⟨b, j⟩ : Lam d)).comp ((continuous_apply (⟨b, i⟩ : Lam d)).comp hi)

/-- The opposite of `projHom` on the opposite subgroup. -/
def projHomOp : (blockH d).op →* (BGL d)ᵐᵒᵖ where
  toFun g := op (projHom d ⟨unop (g : (GL (Lam d) ℂ)ᵐᵒᵖ), g.2⟩)
  map_one' := by
    show op (projHom d 1) = 1
    rw [map_one]; rfl
  map_mul' g h := by
    show op (projHom d (⟨unop (h : (GL (Lam d) ℂ)ᵐᵒᵖ), h.2⟩ * ⟨unop (g : (GL (Lam d) ℂ)ᵐᵒᵖ), g.2⟩)) = _
    rw [map_mul, op_mul]

instance framedStrAction : MulAction (blockH d).op (BStr d) := MulAction.compHom _ (projHomOp d)

lemma continuous_projHomOp : Continuous (projHomOp d) := by
  show Continuous fun g : (blockH d).op => op (projHom d ⟨unop (g : (GL (Lam d) ℂ)ᵐᵒᵖ), g.2⟩)
  exact continuous_op.comp ((continuous_projHom d).comp
    (Continuous.subtype_mk (continuous_unop.comp continuous_subtype_val) _))

set_option maxHeartbeats 1000000 in
instance framedStr_continuousSMul : ContinuousSMul (blockH d).op (BStr d) := by
  refine ⟨?_⟩
  have h := (continuous_strAct d).comp (((continuous_projHomOp d).comp continuous_fst).prodMk
    (continuous_snd (X := (blockH d).op) (Y := BStr d)))
  exact h

instance t2_blockCone : ∀ b : Fin n, T2Space (StableAdams.SimplicialSpaceRealization.MCone (iota (d b))) :=
  fun _ => StableAdams.SimplicialSpaceRealization.t2Space_mcone _

end StableAdams.ArithmeticFractureSquare.Coherent
