module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The vertex `⟨0⟩` of `N(Fin_*)`

`g0 : Δ[0] ⟶ N(Fin_*)` is the vertex `⟨0⟩` of the nerve of finite pointed sets.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits MorphismProperty

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PrefixSlice

/-- The vertex `⟨0⟩` of `N(Fin_*)`. -/
abbrev g0 : (Δ[0] : SSet.{1}) ⟶ CoCart.NFin.{1} := SSet.yonedaEquiv.symm (CoCart.vtx 0)

variable (p : ℕ)

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
