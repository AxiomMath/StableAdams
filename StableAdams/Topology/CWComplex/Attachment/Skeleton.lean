module

public import StableAdams.Topology.CWComplex.Attachment.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Closed sets in an attachment of relative CW pairs

For `Y = Attach hAB a`, the attachment of a family of relative CW pairs `(B_i, A_i)` along
`a_i : A_i → X`, `isClosed_attach_of`: a subset of `Y` is closed when its preimage in `X` is
closed and its traces on every `B_i` are closed in the ambient space.
-/

open Topology Set Metric StableAdams.ArithmeticFractureSquare.NDR

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.CWHEP

section Skeleta

variable {ι : Type u} {Z : ι → Type v} [∀ i, TopologicalSpace (Z i)] [∀ i, T2Space (Z i)]
  {Bs As : ∀ i, Set (Z i)} [∀ i, RelCWComplex (Bs i) (As i)]
  {X : Type w} [TopologicalSpace X] (hAB : ∀ i, As i ⊆ Bs i) (a : ∀ i, C(As i, X))

/-! ### Closedness in the attachment, tested on the base and the closed cells -/

omit [∀ i, T2Space (Z i)] [∀ i, RelCWComplex (Bs i) (As i)] in
/-- A subset of `Y` is closed when its preimage in `X` is closed and its traces on every `B_i`
are closed in the ambient space. -/
theorem isClosed_attach_of {T : Set (Attach hAB a)} (hX : IsClosed (inBase hAB a ⁻¹' T))
    (hB : ∀ i, IsClosed (Subtype.val '' (inCell hAB a i ⁻¹' T) : Set (Z i))) : IsClosed T := by
  rw [← (isQuotientMap_attach hAB a).isClosed_preimage, isClosed_sum_iff]
  refine ⟨isClosed_sigma_iff.2 fun i => ?_, hX⟩
  have := (hB i).preimage (continuous_subtype_val (p := (· ∈ Bs i)))
  rw [preimage_image_eq _ Subtype.val_injective] at this
  exact this

end Skeleta

end StableAdams.ArithmeticFractureSquare.CWHEP
