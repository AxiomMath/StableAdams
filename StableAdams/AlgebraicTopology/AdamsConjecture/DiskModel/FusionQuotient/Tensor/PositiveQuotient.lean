module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.SubstringSwap
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.BlockDiagonalMove
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.FusionMove
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The tensor respects the positive face-fusion relation

* **`zRelP_tens_left`**: the tensor respects every generator of `ZRelP` in its first factor (`zRelP_tens_fuse_left`, `zRelP_tens_rel_left`, `zRelP_tens_block_left`);
* `castP_castP`, `castP_self`, `gPreP_inv_gPreP`, `eqvGen_map`: transport and frame-action bookkeeping;
* **`eqv_tens_right`**: in its second factor the tensor respects every generator up to the generated equivalence,
  through the substring swap (`zRelP_tens_swap`);
* `permGL_symm_eq_monoGL`: the inverse permutation's permutation matrix is the monomial matrix of the
  permutation.
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {M M' : ℕ}

/-- **The tensor respects every generator in its first factor.** -/
theorem zRelP_tens_left {p₁ p₂ : PreP M} (r : ZRelP M p₁ p₂) (q : PreP M') :
    ZRelP (M + 1 + M') (preTens p₁ q) (preTens p₂ q) := by
  cases r with
  | block c u h x s => exact zRelP_tens_block_left c u h x s q
  | relabel n e hM ρ u x s => exact zRelP_tens_rel_left ρ e hM u x s q
  | fuse n e hM u x s hC => exact zRelP_tens_fuse_left n e hM u x s hC q

theorem castP_castP {A B C : ℕ} (h₁ : A = B) (h₂ : B = C) (p : PreP A) :
    castP h₂ (castP h₁ p) = castP (h₁.trans h₂) p := by
  subst h₁ h₂
  rw [castP_rfl, castP_rfl]

theorem castP_self {A : ℕ} (h : A = A) (p : PreP A) : castP h p = p := castP_rfl p

theorem gPreP_inv_gPreP (g : GL (Fin (M + 1)) ℂ) (p : PreP M) : gPreP g⁻¹ (gPreP g p) = p := by
  obtain ⟨c, ⟨u, x⟩, s⟩ := p
  show (⟨c, ((g⁻¹ * (g * u), x), s)⟩ : PreP M) = _
  rw [inv_mul_cancel_left]

theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (hf : ∀ a b, r a b → s (f a) (f b)) {a b : α} (h : Relation.EqvGen r a b) : Relation.EqvGen s (f a) (f b) := by
  induction h with
  | rel a b hab => exact Relation.EqvGen.rel _ _ (hf a b hab)
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **The tensor respects every generator in its second factor, up to the generated equivalence.** -/
theorem eqv_tens_right (p : PreP M) {q₁ q₂ : PreP M'} (r : ZRelP M' q₁ q₂) :
    Relation.EqvGen (ZRelP (M + 1 + M')) (preTens p q₁) (preTens p q₂) := by
  -- in grade `M' + 1 + M`: the swapped tensors are related through the first-factor law
  have h₁ := zRelP_tens_swap q₁ p
  have h₂ := zRelP_tens_swap q₂ p
  have hmid := zRelP_tens_left r p
  have hA : Relation.EqvGen (ZRelP (M' + 1 + M))
      (gPreP (permGL (blockSwap (M' + 1) (M + 1)).symm) (castP (tens_swap_grade M' M) (preTens p q₁)))
      (gPreP (permGL (blockSwap (M' + 1) (M + 1)).symm) (castP (tens_swap_grade M' M) (preTens p q₂))) :=
    (Relation.EqvGen.rel _ _ h₁).trans _ _ _ ((Relation.EqvGen.rel _ _ hmid).trans _ _ _
      (Relation.EqvGen.rel _ _ h₂).symm)
  -- undo the frame translation and the grade transport
  have hB := eqvGen_map (fun z => castP (tens_swap_grade M M')
      (gPreP (permGL (blockSwap (M' + 1) (M + 1)).symm)⁻¹ z))
    (fun a b hab => zRelP_castP _ (zRelP_gPreP _ hab)) hA
  simp only [gPreP_inv_gPreP, castP_castP, castP_self] at hB
  exact hB

theorem permGL_symm_eq_monoGL {k : ℕ} (π : Equiv.Perm (Fin k)) :
    permGL π.symm = monoGL π fun _ => (1 : ℂˣ) := by
  apply Units.ext
  ext i j
  show (π.symm.toPEquiv.toMatrix : Matrix (Fin k) (Fin k) ℂ) i j = monoMat π (fun j => ((1 : ℂˣ) : ℂ)) i j
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, monoMat,
    Matrix.of_apply, Units.val_one, Equiv.symm_apply_eq]

end StableAdams.ArithmeticFractureSquare.Coherent
