module

public import StableAdams.CategoryTheory.Operad.FreeAlgebraSpace
public import StableAdams.CategoryTheory.Operad.ReducedTerms

@[expose] public section

/-!
# The space `K₊`

For a type `K`, `Kp K` is the pointed type `K₊ = K ⊔ *`, whose basepoint is the added point. For
a topological space `K` it carries the topology of the disjoint union.
-/

open CategoryTheory Topology

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ConstantCotensorPrefixCompletion.OpTop

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.TopModel StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.OpCells StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.OpTerms
 StableAdams.GammaSpaceHomotopyTheory.CGLimits StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

variable {P : TopOperad.{u}} [Unique (car (P.O 0))]

/-! ### Adjoining a basepoint -/

/-- `K₊ = K ⊔ *`. -/
abbrev Kp (K : Type u) : Pointed.{u} := ⟨K ⊕ PUnit.{u + 1}, Sum.inr PUnit.unit⟩

instance (K : Type u) [TopologicalSpace K] : TopologicalSpace (Kp K).X :=
  inferInstanceAs (TopologicalSpace (K ⊕ PUnit.{u + 1}))

end StableAdams.GammaSpaceHomotopyTheory.ConstantCotensorPrefixCompletion.OpTop
