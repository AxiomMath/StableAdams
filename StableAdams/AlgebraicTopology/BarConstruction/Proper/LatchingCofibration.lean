module

public import StableAdams.AlgebraicTopology.BarConstruction.Proper.LatchingSubspace
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Closed cofibrant latching maps of the bar constructions

The bars are internal nerves:
* `B(E, H, *)` is the nerve of the action category `E ⋊ H` of a CGWH right `H`-space
  `α : ContRightAction E H`, with `N_n ≅ E ×ₖ Hⁿ` (`ContRightAction.levelHomeomorph`);
* the two-sided form `B(E, H, Y)` is the nerve of `twoSidedCat`, with
  `N_n ≅ E ×ₖ Hⁿ ×ₖ Y` (`levelHomeomorph₂`).

For any monoid `H` whose unit has NDR data `D : NDRPair {1}`, every latching inclusion of
these bars has explicit NDR data and is therefore a closed HEP inclusion
(`action_latching_isClosedHEP`, `twoSided_latching_isClosedHEP`): in degree `m + 1` the
latching subspace is the union of the coordinate-unit subspaces (with the `E`, `Y` factors) and the
NDR data are explicit (`ndrCoordUnitUnion`, clocks `t · min(1, m_i / u_i)`); in degree
zero the latching subspace is empty. The unit NDR data exist for `H = Circle` (`ndrUnitCircle`, a
cutoff deformation) and for any discrete `H` (`ndrUnitDiscrete`).
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.NDR unitInterval

noncomputable section

universe u w

namespace StableAdams.ArithmeticFractureSquare.Bar

/-! ### Generic NDR bookkeeping -/

/-- NDR data transported along an equality of subsets. -/
def NDRPair.ofEq {X : Type*} [TopologicalSpace X] {A B : Set X} (D : NDRPair A) (h : A = B) :
    NDRPair B where
  u := D.u
  h := D.h
  preimage_zero := h ▸ D.preimage_zero
  h_zero := D.h_zero
  h_fix := fun a ha => D.h_fix a (h ▸ ha)
  h_mem := fun x t h1 h2 => h ▸ D.h_mem x t h1 h2

/-! ### The action bar `B(E, H, *)` -/

section ActionBar

variable {X G : Type u} [TopologicalSpace X] [TopologicalSpace G] [Monoid G]
  (α : ContRightAction X G)

/-- NDR data for `E × A ⊆ E × Hᵐ⁺¹`, `A` the union of the coordinate-unit subspaces. -/
def unitUnionNDR (D : NDRPair ({1} : Set G)) (m : ℕ) :
    NDRPair ((univ : Set X) ×ˢ (coordUnitUnion ({1} : Set G) : Set (Fin (m + 1) → G))) :=
  ndrProd (ndrUniv X) (ndrCoordUnitUnion D)

/-- **NDR data for the latching inclusion of `B(E, H, *)` in degree `m + 1`.** -/
def actionLatchingNDR (D : NDRPair ({1} : Set G)) (m : ℕ) : NDRPair (latchingSet α.actionCat (m + 1)) :=
  NDRPair.ofEq (NDRPair.transfer (NDRPair.toKSpace (unitUnionNDR D m))
    (α.levelHomeomorph (m + 1)).symm) (ActionBar.actionCat_latchingSet_succ α m).symm

/-- The latching inclusions of `B(E, H, *)` are closed HEP inclusions, in every degree. -/
theorem action_latching_isClosedHEP (D : NDRPair ({1} : Set G)) (n : ℕ) : IsClosedHEP.{w} (latchingSet α.actionCat n) := by
  cases n with
  | zero => rw [latchingSet_zero]; exact (ndrEmpty _).isClosedHEP
  | succ m => exact (actionLatchingNDR α D m).isClosedHEP

end ActionBar

/-! ### The two-sided bar `B(E, H, Y)` -/

section TwoSidedBar

variable {X G Y : Type u} [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace Y] [Monoid G]
  (α : ContRightAction X G) (β : ContLeftAction G Y)

/-- NDR data for `E × A × Y ⊆ E × Hᵐ⁺¹ × Y`. -/
def unitUnionNDR₂ (D : NDRPair ({1} : Set G)) (m : ℕ) :
    NDRPair ((univ : Set X) ×ˢ ((coordUnitUnion ({1} : Set G) : Set (Fin (m + 1) → G)) ×ˢ
      (univ : Set Y))) :=
  ndrProd (ndrUniv X) (ndrProd (ndrCoordUnitUnion D) (ndrUniv Y))

/-- **NDR data for the latching inclusion of the two-sided bar in degree `m + 1`.** -/
def twoSidedLatchingNDR (D : NDRPair ({1} : Set G)) (m : ℕ) : NDRPair (latchingSet (α.twoSidedCat β) (m + 1)) :=
  NDRPair.ofEq (NDRPair.transfer (NDRPair.toKSpace (unitUnionNDR₂ D m))
    (α.levelHomeomorph₂ β (m + 1)).symm) (TwoSidedBar.twoSidedCat_latchingSet_succ α β m).symm

/-- The latching inclusions of the two-sided bar are closed HEP inclusions, in every degree. -/
theorem twoSided_latching_isClosedHEP (D : NDRPair ({1} : Set G)) (n : ℕ) :
    IsClosedHEP.{w} (latchingSet (α.twoSidedCat β) n) := by
  cases n with
  | zero => rw [latchingSet_zero]; exact (ndrEmpty _).isClosedHEP
  | succ m => exact (twoSidedLatchingNDR α β D m).isClosedHEP

end TwoSidedBar

end StableAdams.ArithmeticFractureSquare.Bar
