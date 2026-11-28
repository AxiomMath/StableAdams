module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.MooreComplex
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.UnderlyingKanComplex
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.KanComplexW
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.WeakHomotopyEquivalence
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homology isomorphisms of simplicial modules are Kan–Quillen weak equivalences

A map `f : G ⟶ H` of simplicial `R`-modules inducing isomorphisms on all homology modules of the
normalized Moore complexes is bijective on components and on every positive homotopy set at every
vertex (by `piZeroEquiv` and `vertexEquiv` and their naturality), i.e. satisfies the Kan test
`StableAdams.GammaSpaceHomotopyTheory.KanW`. Hence it satisfies Riou's `W` and is a weak
equivalence of the selected Kan–Quillen model `SSetW.IsWeakEquivalence` (its geometric realization
is a weak homotopy equivalence), by the comparisons
`SimplicialModelFunctionComplex.riouW_iff_kanW` and
`SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence`.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology

universe u v

namespace StableAdams.ArithmeticFractureSquare.SimplicialModel

open SSet StableAdams.GammaSpaceHomotopyTheory KanCx

variable {R : Type u} [Ring R] {G H : SimplicialObject (ModuleCat.{v} R)}

/-- The underlying map of simplicial sets of a map of simplicial modules. -/
abbrev Umap (f : G ⟶ H) : U G ⟶ U H := Functor.whiskerRight f (forget (ModuleCat.{v} R))

/-- **Kan test** for a map of simplicial modules inducing homology isomorphisms. -/
theorem kanW_of_isIso_homologyMap (f : G ⟶ H)
    (hf : ∀ n, IsIso (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{v} R)).map f) n)) :
    KanW (Umap f) := by
  refine ⟨?_, fun n x => ?_⟩
  · exact (bijective_iff_of_conj _ _ (piZeroEquiv_naturality G f)).2
      (ConcreteCategory.bijective_of_isIso _)
  · exact (bijective_iff_of_conj _ _ (vertexEquiv_naturality n f x)).2
      (ConcreteCategory.bijective_of_isIso _)

theorem kanW_of_quasiIso (f : G ⟶ H)
    [QuasiIso ((normalizedMooreComplex (ModuleCat.{v} R)).map f)] : KanW (Umap f) :=
  kanW_of_isIso_homologyMap f fun n =>
    (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance

/-- Riou's weak equivalences. -/
theorem riouW_of_quasiIso (f : G ⟶ H)
    [QuasiIso ((normalizedMooreComplex (ModuleCat.{v} R)).map f)] : Models.Riou.W (Umap f) :=
  (SimplicialModelFunctionComplex.riouW_iff_kanW _).2 (kanW_of_quasiIso f)

/-- **A homology isomorphism of normalized Moore complexes is a Kan–Quillen weak equivalence.** -/
theorem isWeakEquivalence_of_quasiIso (f : G ⟶ H)
    [QuasiIso ((normalizedMooreComplex (ModuleCat.{v} R)).map f)] :
    SSetW.IsWeakEquivalence (Umap f) :=
  (SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).1 (riouW_of_quasiIso f)

theorem isWeakEquivalence_of_isIso_homologyMap (f : G ⟶ H)
    (hf : ∀ n, IsIso (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{v} R)).map f) n)) :
    SSetW.IsWeakEquivalence (Umap f) :=
  (SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).1
    ((SimplicialModelFunctionComplex.riouW_iff_kanW _).2 (kanW_of_isIso_homologyMap f hf))

end StableAdams.ArithmeticFractureSquare.SimplicialModel
