module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Degreewise
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points of a mapping complex in higher degrees

`eHomEquiv_app`: for an arrow `f : X ⟶ Y` of a simplicial category, the point of the mapping
complex `sHom X Y` in degree `n` given by `eHomEquiv f` is the degeneracy, along `[n] → [0]`, of
its vertex.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory HomotopicalAlgebra MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.NerveToCoherentNaturality

open StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

attribute [local instance] KanQuillen.modelCategory

/-- The point of a vertex in degree `n` is its degeneracy. -/
lemma eHomEquiv_app {C : Type (u + 1)} [Category.{u + 1} C] [SimplicialCategory C] {X Y : C} (f : X ⟶ Y)
    (n : ℕ) (x : (𝟙_ SSet.{u + 1}).obj (op ⦋n⦌)) :
    (eHomEquiv SSet.{u + 1} f).app (op ⦋n⦌) x =
      (sHom X Y).map (toZeroD n).op ((eHomEquiv SSet.{u + 1} f).app (op ⦋0⦌) PUnit.unit) :=
  NatTrans.naturality_apply (eHomEquiv SSet.{u + 1} f) (toZeroD n).op PUnit.unit

end StableAdams.GammaSpaceHomotopyTheory.NerveToCoherentNaturality
