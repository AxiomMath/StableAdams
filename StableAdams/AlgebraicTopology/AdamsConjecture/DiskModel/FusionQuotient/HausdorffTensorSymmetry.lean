module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.HausdorffQuotient
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.Associativity
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.PositiveQuotient
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Symmetry and associativity of the Hausdorff pointed object

* `castB_rfl`, `castT`, `castT_tM`: grade transport `h ▸ _` on `ZT` and its compatibility with the quotient-level
  transport `castB`;
* **`tensT_swap`**: `(w ⊗ w') · σ = h ▸ (w' ⊗ w)` with the constant symmetry label
  `σ = permGL (blockSwap (M + 1) (M' + 1))⁻¹ = monoGL (blockSwap (M + 1) (M' + 1)) 1` (`permGL_symm_eq_monoGL`,
  the realized `(𝒟, GL)` label of `glPt_sigR`), from `tensB_swap`;
* **`tensT_assoc`**: `h ▸ ((w ⊗ w') ⊗ w'') = w ⊗ (w' ⊗ w'')`, from `tensB_assoc`.
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite StableAdams.SectionedFibrationClassification Topology Set
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {M M' M'' : ℕ}

theorem castB_rfl {A : ℕ} (z : ZQB A) : castB rfl z = z := by
  induction z using Quot.ind with
  | mk p => exact congrArg (Quot.mk _) (castP_rfl p)

/-- Grade transport on the Hausdorff object. -/
def castT {A B : ℕ} (h : A = B) (w : ZT A) : ZT B := h ▸ w

theorem castT_tM {A B : ℕ} (h : A = B) (z : ZK A) : castT h (tM z) = tM (show ZK B from castB h (show ZQB A from z)) := by
  subst h
  show tM z = tM (show ZK A from castB rfl (show ZQB A from z))
  rw [castB_rfl]

/-- The constant symmetry label: the block-swap permutation matrix. -/
abbrev sigT (M M' : ℕ) : GL (Fin (M + 1 + (M' + 1))) ℂ := permGL (blockSwap (M + 1) (M' + 1)).symm

theorem sigT_eq_monoGL (M M' : ℕ) : sigT M M' = monoGL (blockSwap (M + 1) (M' + 1)) fun _ => (1 : ℂˣ) :=
  permGL_symm_eq_monoGL _

theorem actK_tensK_sigT (z : ZK M) (z' : ZK M') :
    actK (tensK z z') (sigT M M') = (show ZK (M + 1 + M') from castB (tens_swap_grade M M') (tensB z' z)) := by
  show gZB (sigT M M')⁻¹ (tensB z z') = castB (tens_swap_grade M M') (tensB z' z)
  rw [← tensB_swap z z', gZB_mul, inv_mul_cancel, gZB_one]

/-- **The symmetry of the Hausdorff pointed object.** -/
theorem tensT_swap (w : ZT M) (w' : ZT M') :
    actT (tensT w w') (sigT M M') = castT (tens_swap_grade M M') (tensT w' w) := by
  induction w using T2Quotient.inductionOn with
  | h z =>
    induction w' using T2Quotient.inductionOn with
    | h z' =>
      show actT (tM (tensK z z')) (sigT M M') = castT (tens_swap_grade M M') (tM (tensK z' z))
      rw [actT_tM, castT_tM, actK_tensK_sigT]
      rfl

/-- **The associativity of the Hausdorff pointed object.** -/
theorem tensT_assoc (w : ZT M) (w' : ZT M') (w'' : ZT M'') :
    castT (tens_assoc_grade M M' M'') (tensT (tensT w w') w'') = tensT w (tensT w' w'') := by
  induction w using T2Quotient.inductionOn with
  | h z =>
    induction w' using T2Quotient.inductionOn with
    | h z' =>
      induction w'' using T2Quotient.inductionOn with
      | h z'' =>
        show castT (tens_assoc_grade M M' M'') (tM (tensK (tensK z z') z'')) = tM (tensK z (tensK z' z''))
        rw [castT_tM]
        exact congrArg tM (tensB_assoc (show ZQB M from z) (show ZQB M' from z') (show ZQB M'' from z''))

end StableAdams.ArithmeticFractureSquare.Coherent
