module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.Basic
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.WeakInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Levelwise weak invariance of the ordinary realization (`proper-simplicial-levelwise-weak-invariance`)

**`isWeak_map_of_levelwise`**: a levelwise classical weak homotopy equivalence `f : W ⟶ Z` between
proper simplicial CGWH spaces induces a weak homotopy equivalence `Q(f) : Q(W) → Q(Z)` of the
actual ordinary realizations. The levels may have arbitrary cardinality and need not have CW type;
no homotopy inverse of any `fₙ` is used.

The proof: latching invariance (`isWeak_latchRestr`, finite direct induction over the proper
surjections), the attaching subspaces (`isWeak_attachMap`), the skeletal induction
(`isWeak_mapT`, closed-HEP pushout gluing along `P_n ⊂ Zₙ × Δⁿ`), and the passage through the
closed sequential union (`isWeak_map_of_stages`).
-/

noncomputable section

open CategoryTheory Limits Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {W Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (f : W ⟶ Z) (hW : IsCGWHSimplicial W)
  (hZ : IsCGWHSimplicial Z) (hPW : IsProperSimplicialSpace W) (hPZ : IsProperSimplicialSpace Z)
  (hf : ∀ n, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (f.app n).hom)
include hW hZ hPW hPZ hf

/-- **Levelwise weak invariance of the ordinary realization.** -/
theorem isWeak_map_of_levelwise : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (map f) :=
  isWeak_map_of_stages f hW hZ hPW hPZ (isWeak_mapT f hW hZ hPW hPZ hf fun n =>
    isWeak_attachMap f n hW hZ (hf _) (isWeak_latchRestr f hW hZ hPW hPZ hf n))

end StableAdams.SimplicialSpaceRealization
