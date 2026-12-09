module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `π₀` of a simplicial map on a vertex

`mapπ₀_mk'`: a simplicial map `a : X ⟶ Y` sends the component of a vertex `x` to the component
of `a x`.
-/

open CategoryTheory Limits HomotopicalAlgebra Simplicial

universe w

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.NerveToCoherentNaturality

open SSet

attribute [local instance] KanQuillen.modelCategory

lemma mapπ₀_mk' {X Y : SSet.{w}} (a : X ⟶ Y) (x : X _⦋0⦌) :
    SSet.mapπ₀ a (SSet.π₀.mk x) = SSet.π₀.mk (a.app _ x) := SSet.mapπ₀_mk a x

end StableAdams.GammaSpaceHomotopyTheory.NerveToCoherentNaturality
