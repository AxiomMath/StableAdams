module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.RealizedStructureMap
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization of the coordinate wedge

For pointed simplicial sets `X, Y`, the simplicial wedge `W ⊆ X × Y` (pairs with a basepoint
coordinate) realizes, under the CGWH product homeomorphism `|X × Y| ≃ₜ k(|X| × |Y|)`, onto the
closed subspace `(|X| × {*}) ∪ ({*} × |Y|)`. The inclusions of `|X|` and `|Y|` are the coordinate insertions at the
realized basepoints.
-/

open CategoryTheory Limits Opposite Topology Simplicial MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace Wedge

open PtSSet RealizationPiZero ProdSimplex

variable (X Y : PtSSet.{u})

variable {X}

lemma simplex_point {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) :
    simplex (K := toSSet.obj X) (X.obj (op ⦋n⦌)).point t = realBase X := by
  have h := simplex_naturality (basepoint X)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)) t
  exact h.symm.trans (toTop_map_const_eq_realBase (basepoint X) (fun _ _ => rfl) _)

variable (X)

end Wedge

end StableAdams.GammaSpaceHomotopyTheory
