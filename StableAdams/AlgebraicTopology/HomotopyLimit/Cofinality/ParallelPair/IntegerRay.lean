module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Cofinality.ParallelPair.IntegerLine
public import Mathlib.CategoryTheory.PathCategory.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.FreeCategory.OrientedTree
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.SignedPath

namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

/-- Index zero is the target with no predecessor in the nonnegative action. -/
@[ext] structure Vertex where
  index : ℕ
  deriving DecidableEq, Inhabited

def toLine (a : Vertex) : OrbitIndex.Vertex := ⟨(a.index : ℤ) - 1⟩

private theorem inj : Function.Injective toLine := by
  intro a b h
  have eq := congrArg OrbitIndex.Vertex.coord h
  apply Vertex.ext
  dsimp [toLine] at eq
  omega

instance : Quiver.{0} Vertex where
  Hom a b := toLine a ⟶ toLine b

private theorem adjacent (a b : Vertex) :
    (undirected Vertex).Adj a b ↔ (undirected OrbitIndex.Vertex).Adj (toLine a) (toLine b) :=
  and_congr_left fun _ => inj.ne_iff.symm

private def inclusion : (undirected Vertex) →g (undirected OrbitIndex.Vertex) where
  toFun := toLine
  map_rel' := (adjacent _ _).mp

private theorem fromZero (n : ℕ) : (undirected Vertex).Reachable ⟨0⟩ ⟨n⟩ := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    apply ih.trans
    apply SimpleGraph.Adj.reachable
    apply (adjacent _ _).2
    apply (OrbitIndex.adjacent_iff _ _).2
    exact Or.inl (by dsimp [toLine]; omega)

theorem integerRay_isTree : IsOrientedTree Vertex where
  no_loops a := integerLine_isTree.no_loops (toLine a)
  no_parallel a b := integerLine_isTree.no_parallel (toLine a) (toLine b)
  no_antiparallel a b := integerLine_isTree.no_antiparallel (toLine a) (toLine b)
  isTree := ⟨⟨fun a b => (fromZero a.index).symm.trans (fromZero b.index)⟩,
    SimpleGraph.IsAcyclic.comap inclusion inj integerLine_isTree.isTree.isAcyclic⟩

theorem integerRay_contractible : StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.WContr (nerve (Paths Vertex)) :=
  StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion.wcontr_nerve_paths_tree integerRay_isTree

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
