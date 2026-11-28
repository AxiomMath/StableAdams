module

public import StableAdams.Topology.CWComplex.HomotopyType.WellPointed
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Whitehead's theorem for spaces of CW homotopy type

`whitehead_cwType`: a cubical weak homotopy equivalence between spaces of (unpointed) CW homotopy
type is the forward map of a homotopy equivalence. It restates
`StableAdams.ArithmeticFractureSquare.CWHEP.homotopyEquiv_of_weakEquivalence_cwType`, which
transports `StableAdams.ArithmeticFractureSquare.Serre.whitehead_cw` along the CW models.
-/

open unitInterval Topology Set StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.NDR

universe u w

namespace StableAdams.ArithmeticFractureSquare.BasedHomotopyInvariance

/-- **Whitehead for CW type** (unpointed): restated from
`StableAdams.ArithmeticFractureSquare.CWHEP.homotopyEquiv_of_weakEquivalence_cwType`. -/
theorem whitehead_cwType {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : CWHEP.HasCWType X) (hY : CWHEP.HasCWType Y) (f : C(X, Y))
    (hf : Serre.IsCubicalWeakEquivalence f) :
    ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f :=
  CWHEP.homotopyEquiv_of_weakEquivalence_cwType hX hY f hf

end StableAdams.ArithmeticFractureSquare.BasedHomotopyInvariance
