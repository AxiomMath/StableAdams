module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.HausdorffQuotient
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.SphereLeg
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The leg `b` in the conventions of `GL(ℂ, 𝕊)`

* `smashProd_eq_onePointProd`, `map_append_splitFin`, **`bPreP_tens_cs`**: the cube-family tensor law of `bPreP_tens` in the form of the block smash `csSmash` (concatenation of coordinates);
* `bB_tens`, `bK_tens`, `bT_tens`: the leg `b` carries the tensor to `csSmash`;
* `bB_frame`, `trInvN_inv`: the leg `b` carries the frame action of `g` to the action of the
  transpose-inverse label `trInvN g`, and `trInvN` commutes with inverses.
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite StableAdams.SectionedFibrationClassification Topology Set GradedPermCat
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.Graded

variable {M M' : ℕ}

theorem smashProd_eq_onePointProd {U W : Type} (x : OnePoint U) (y : OnePoint W) :
    smashProd x y = onePointProd (x, y) := by
  induction x using OnePoint.rec with
  | infty => rw [smashProd_infty_left]; rfl
  | coe u =>
    induction y using OnePoint.rec with
    | infty => rw [smashProd_infty_right]; rfl
    | coe w => rfl

theorem map_append_splitFin {a b : ℕ} (X : OnePoint (Fin (a + b) → ℂ)) :
    OnePoint.map (fun p : (Fin a → ℂ) × (Fin b → ℂ) => Fin.append p.1 p.2)
      (OnePoint.map (splitFin (a := a) (b := b)) X) = X := by
  induction X using OnePoint.rec with
  | infty => rfl
  | coe v =>
    show ((Fin.append (fun i => v (Fin.castAdd b i)) (fun j => v (Fin.natAdd a j)) : Fin (a + b) → ℂ) :
      OnePoint (Fin (a + b) → ℂ)) = v
    rw [Fin.append_castAdd_natAdd]

/-- **The `b`-law of the tensor in the form of the block smash.** -/
theorem bPreP_tens_cs (p : PreP M) (p' : PreP M') :
    bPreP (preTens p p') = csSmash (M + 1) (M' + 1) (bPreP p, bPreP p') := by
  have h := congrArg (OnePoint.map (fun q : (Fin (M + 1) → ℂ) × (Fin (M' + 1) → ℂ) => Fin.append q.1 q.2))
    (bPreP_tens p p')
  rw [map_append_splitFin] at h
  rw [h, smashProd_eq_onePointProd]
  rfl

theorem bB_tens (z : ZQB M) (z' : ZQB M') : bB (tensB z z') = csSmash (M + 1) (M' + 1) (bB z, bB z') := by
  induction z using Quot.ind with
  | mk p =>
    induction z' using Quot.ind with
    | mk p' => exact bPreP_tens_cs p p'

theorem bK_tens (z : ZK M) (z' : ZK M') : bK (tensK z z') = csSmash (M + 1) (M' + 1) (bK z, bK z') :=
  bB_tens (show ZQB M from z) (show ZQB M' from z')

theorem bT_tens (w : ZT M) (w' : ZT M') : bT (tensT w w') = csSmash (M + 1) (M' + 1) (bT w, bT w') := by
  induction w using T2Quotient.inductionOn with
  | h z =>
    induction w' using T2Quotient.inductionOn with
    | h z' => exact bK_tens z z'

theorem bB_frame (g : GL (Fin (M + 1)) ℂ) (z : ZQB M) : bB (gZB g z) = compactAct (trInvN g) (bB z) := by
  induction z using Quot.ind with
  | mk p => exact bN_frame (epsP p.1) p.2.2 g p.2.1.1 p.2.1.2

theorem trInvN_inv {κ : Type*} [Fintype κ] [DecidableEq κ] (g : GL κ ℂ) : trInvN g⁻¹ = (trInvN g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← trInvN_mul, inv_mul_cancel]; exact Units.ext (by
    show ((((1 : GL κ ℂ)⁻¹ : GL κ ℂ) : Matrix κ κ ℂ))ᵀ = 1
    rw [inv_one, Units.val_one, Matrix.transpose_one]))

end StableAdams.ArithmeticFractureSquare.Coherent
