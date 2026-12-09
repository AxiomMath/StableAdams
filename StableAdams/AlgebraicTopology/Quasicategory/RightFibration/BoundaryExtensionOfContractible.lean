module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.Slice.VertexSlice
import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.BoundaryExtension
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.RightInnerFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Kan–Quillen weak clauses of the mapping-space and fibration records

With the weak equivalences `StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence` of the Kan–Quillen model structure:

* final-vertex evaluation `Map_S((Δ[m], σ), Z) → Z_{σ(m)}` of a right fibration is a trivial Kan
  fibration (`arbitrary-base-right-fibration-mapping-complexes`);
* a weak mapping map `Map^R_E(x, y) → Map^R_B(px, py)` of an inner fibration of quasicategories is a
  trivial Kan fibration (`inner-fibration-right-mapping-lifting`);
* a one-sided fibration over a quasicategory whose strict fibers are weakly contractible Kan complexes
  is a trivial Kan fibration (`contractible-fiber-one-sided-fibration-boundary-lifts`);
* a boundary of a quasicategory whose endpoint right mapping space is weakly contractible extends
  (`quasicategory-endpoint-boundary-obstruction-obligation`);
* pre- and postcomposition with a component-invertible vertex are weak equivalences
  (`simplicial-component-category-and-equivalence-composition`).
-/

open CategoryTheory Limits MorphismProperty Simplicial Opposite HomotopicalAlgebra MonoidalCategory

namespace StableAdams.SectionedFibrationClassification

universe v u

open StableAdams.GammaSpaceHomotopyTheory KQ SSet SSet.modelCategoryQuillen

open OrdJoin in
/-- **The endpoint boundary extension, with a weakly contractible mapping space.** For a quasicategory
`Z`, `k ≥ 1` and a boundary `b : ∂Δ[k+1] → Z` with final vertex `y`, if the right mapping space
`Map^R_Z(b(0), y)` is weakly contractible (its map to the point is a Kan–Quillen weak equivalence;
it is automatically Kan), then `b` extends to `Δ[k+1]` with restriction exactly `b`. -/
theorem endpoint_boundary_extension_weak {Z : SSet.{u}} [Quasicategory Z] {k : ℕ} (hk : 1 ≤ k) (y : Z _⦋0⦌)
    (b : (boundary.{u} (k + 1 + 0) : SSet.{u}) ⟶ Z)
    (hb : sufIncl (boundary.{u} k) ⊤ ≫ Subcomplex.homOfLE join_boundary_top_le_boundary ≫ b = vtx y)
    (hW : SSetW.IsWeakEquivalence
      (terminal.from (rightMap ((bInit b).app _ (stdSimplex.const k 0 (op ⦋0⦌))) y))) :
    ∃ β : (Δ[k + 1 + 0] : SSet.{u}) ⟶ Z, (boundary (k + 1 + 0)).ι ≫ β = b := by
  have hK : KanComplex (rightMap ((bInit b).app _ (stdSimplex.const k 0 (op ⦋0⦌))) y) :=
    rmap_kanComplex (vtx y) _
  exact endpoint_boundary_extension hk y b hb fun m => (kan_terminal_weak_iff _).1 hW m

end StableAdams.SectionedFibrationClassification
