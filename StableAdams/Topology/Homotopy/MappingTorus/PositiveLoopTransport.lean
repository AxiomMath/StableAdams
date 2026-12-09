module

public import StableAdams.Topology.Homotopy.MappingTorus.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Transport of the positive mapping-torus loop

The cylinder is a homotopy from the inclusion of the vertex space to its composite with the
self-map. Its path naturality determines the basepoint change without choosing a homotopy inverse
of the self-map.
-/

open unitInterval Topology

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

variable {X : Type*} [TopologicalSpace X] (f : C(X, X))

/-- The defining cylinder gives a homotopy between the two vertex maps. -/
def cylinderHomotopy : (vertex f).Homotopy ((vertex f).comp f) where
  toContinuousMap := cylinder f
  map_zero_left := cylinder_zero f
  map_one_left := cylinder_one f

/-- Traversing a vertex path and then the cylinder is homotopic to traversing the cylinder
and then the image of the vertex path under the self-map. -/
theorem intervalPath_natural {x y : X} (p : Path x y) :
    Path.Homotopic ((p.map (vertex f).continuous).trans (intervalPath f y))
      ((intervalPath f x).trans ((p.map f.continuous).map (vertex f).continuous)) := by
  exact Path.Homotopic.map_trans_evalAt (cylinderHomotopy f) p

open Path.Homotopic.Quotient in
/-- The positive loop at `y` is the conjugate of the positive loop at `x` by the specified
vertex path, traversing the inverse path first. -/
theorem loop_basepointChange [SimplyConnectedSpace X] {x y : X}
    (p : Path x y) (cx : Path (f x) x) (cy : Path (f y) y) :
    mk (loop f y cy) = trans (trans (symm (mk (p.map (vertex f).continuous)))
      (mk (loop f x cx))) (mk (p.map (vertex f).continuous)) := by
  let P := mk (p.map (vertex f).continuous)
  let Q := mk ((p.map f.continuous).map (vertex f).continuous)
  let Hx := mk (intervalPath f x)
  let Hy := mk (intervalPath f y)
  let Cx := mk (cx.map (vertex f).continuous)
  let Cy := mk (cy.map (vertex f).continuous)
  have h : trans P Hy = trans Hx Q :=
    (eq.mpr (intervalPath_natural f p))
  have hc : trans Q Cy = trans Cx P := by
    have e := SimplyConnectedSpace.paths_homotopic ((p.map f.continuous).trans cy) (cx.trans p)
    have e' := e.map (vertex f)
    rw [Path.map_trans, Path.map_trans] at e'
    exact eq.mpr e'
  change trans Hy Cy = trans (trans (symm P) (trans Hx Cx)) P
  calc
    trans Hy Cy = trans (symm P) (trans P (trans Hy Cy)) := by
      rw [← trans_assoc (symm P), symm_trans, refl_trans]
    _ = trans (symm P) (trans (trans P Hy) Cy) := by rw [trans_assoc P]
    _ = trans (symm P) (trans Hx (trans Cx P)) := by rw [h, trans_assoc Hx, hc]
    _ = trans (trans (symm P) (trans Hx Cx)) P := by
      rw [trans_assoc (symm P), trans_assoc Hx]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
