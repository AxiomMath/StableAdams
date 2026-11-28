module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.HomotopyCategory
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Components
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The component category `π₀ C` of the hammock localization of special Γ-spaces

`HammockPi0` identifies the component category `π₀ C = π₀ H(SpecialGamma, W)` (vertices
of the derived mapping spaces `Map_C` modulo their edges, with hammock composition) with
`W⁻¹ SpecialGamma`, by inverse isomorphisms of categories `toLoc`, `fromLoc` under
`SpecialGamma`.

* `P0`, `H0c`: the component category `π₀ C` and the functor `SpecialGamma ⥤ π₀ C`;
* `phi X Y`: `toLoc` on morphisms, `π₀ C(X, Y) → Ho(Q X, Q Y)`;
* `precompPi0 A G`: precomposition with `[u_A]` on `π₀ C`.
-/

open CategoryTheory

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GroupCompletionFunctor

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0

/-- The component category `π₀ C` of the hammock simplicial localization. -/
abbrev P0 : Type 1 := Pi0 W.{0}

/-- `SpecialGamma ⥤ π₀ C`. -/
abbrev H0c : SpecialGamma.{0} ⥤ P0 := H0 W.{0}

/-- `toLoc` on `π₀ C(X, Y) → Ho(Q X, Q Y)`. -/
abbrev phi (X Y : SpecialGamma.{0}) : (H0c.obj X ⟶ H0c.obj Y) → (Qh.obj X ⟶ Qh.obj Y) :=
  fun h => (toLoc W.{0}).map h

/-- Precomposition with `[u_A]` on `π₀ C`. -/
abbrev precompPi0 (A G : SpecialGamma.{0}) :
    (H0c.obj (Lsp.obj A) ⟶ H0c.obj G) → (H0c.obj A ⟶ H0c.obj G) :=
  fun h => H0c.map (etaSp.app A) ≫ h

end StableAdams.GammaSpaceHomotopyTheory.GroupCompletionFunctor
