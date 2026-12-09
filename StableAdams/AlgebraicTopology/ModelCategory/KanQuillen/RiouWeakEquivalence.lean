module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.KanComplexW
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularFunctorModels
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.WeakHomotopyEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.BasepointBijective
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The weak-equivalence predicates installed by Riou's model structures

Adapted from J. Riou's `topcat-model-category`:
* `TopCat.modelCategory`'s `CategoryWithWeakEquivalences` instance (Riou `6c0c356`,
  `TopCatModelCategory/TopCat/W.lean`): `weakEquivalences := SSet.KanComplex.W.inverseImage
  TopCat.toSSet`;
* `SSet.modelCategoryQuillen`'s instance (Riou `6c0c356`,
  `TopCatModelCategory/SSet/CategoryWithWeakEquivalences.lean`): `weakEquivalences :=
  (weakEquivalences TopCat).inverseImage SSet.toTop`;
with `TopCat.toSSet`, `SSet.toTop` the legacy functors `R_o`, `L_o`.

Main results: `WTop_iff : W_Top f ↔ W (R_o f)` and
`WSSet_iff : W_sSet a ↔ W_Top (L_o a)`.  As a separate comparison,
`WTop_iff_isWeakHomotopyEquivalence` identifies `W_Top` with classical weak homotopy equivalences.
-/

open CategoryTheory Simplicial HomotopicalAlgebra

universe u

set_option autoImplicit false

namespace StableAdams.GammaSpaceHomotopyTheory.Models.CoordinateSimplex

/-- Riou's topological weak equivalences: `W_Top := W.inverseImage R_o`. -/
def WTop : MorphismProperty TopCat.{u} := Riou.W.inverseImage toSSet

/-- Riou's simplicial weak equivalences: `W_sSet := W_Top.inverseImage L_o`. -/
def WSSet : MorphismProperty SSet.{u} := WTop.inverseImage realization

/-- **`W_Top(f) ⇔ W(R f)`.** -/
theorem WTop_iff {Y Z : TopCat.{u}} (f : Y ⟶ Z) : WTop f ↔ Riou.W (toSSet.map f) := Iff.rfl

/-- **`W_sSet(a) ⇔ W_Top(L a)`.** -/
theorem WSSet_iff {K L : SSet.{u}} (a : K ⟶ L) : WSSet a ↔ WTop (realization.map a) := Iff.rfl

/-- `W_Top` is the class of weak homotopy equivalences (π₀ and cubical homotopy groups). -/
theorem WTop_iff_isWeakHomotopyEquivalence {Y Z : TopCat.{u}} (f : Y ⟶ Z) :
    WTop f ↔ IsWeakHomotopyEquivalence f.hom := by
  have : SSet.KanComplex (toSSet.obj Y) := kanComplex_of_iso (toSSetIsoBaseline.app Y).symm
  have : SSet.KanComplex (toSSet.obj Z) := kanComplex_of_iso (toSSetIsoBaseline.app Z).symm
  have hY : Riou.W (toSSetIsoBaseline.hom.app Y) := Riou.W.of_iso (toSSetIsoBaseline.app Y)
  have hZ : Riou.W (toSSetIsoBaseline.hom.app Z) := Riou.W.of_iso (toSSetIsoBaseline.app Z)
  rw [WTop_iff, ← Riou.W.postcomp_iff _ _ hZ, toSSetIsoBaseline.hom.naturality f,
    Riou.W.precomp_iff _ _ hY, Riou.W_iff', ← kanW_sing_iff, KanW]
  refine and_congr Iff.rfl (forall_congr' fun n => forall_congr' fun x => ?_)
  exact Riou.bijective_riou_iff_kanCx _ _ _ _ _

end StableAdams.GammaSpaceHomotopyTheory.Models.CoordinateSimplex
