module

public import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.PreservesWeakEquivalences
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy category `Ho = W⁻¹ SpecialGamma`

The setting is the
homotopy category `Ho = W⁻¹ SpecialGamma` (Mathlib's `W.Localization`; by
`HammockPi0.toLoc`/`fromLoc` it is isomorphic, under `SpecialGamma`, to `π₀` of the hammock
simplicial category `C = H(SpecialGamma, W)`, i.e. its morphisms are the components of the derived
mapping spaces `Map_C`).

* `Ho`, `Qh`: the homotopy category and its localization functor `SpecialGamma ⥤ Ho`;
* `precompHo A G : Ho(Q G_A^s, Q G) → Ho(Q A, Q G)`, `h ↦ Q u_A ≫ h`: precomposition with the unit.
-/

open CategoryTheory Limits

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GroupCompletionFunctor

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma

/-- The homotopy category `W⁻¹ SpecialGamma` of the coherent model. -/
abbrev Ho : Type 1 := (W.{0}).Localization

/-- The localization functor. -/
abbrev Qh : SpecialGamma.{0} ⥤ Ho := (W.{0}).Q

/-- The precomposition map `Ho(Q G_A^s, Q G) → Ho(Q A, Q G)`, `h ↦ Q u_A ≫ h`. -/
abbrev precompHo (A G : SpecialGamma.{0}) :
    (Qh.obj (Lsp.obj A) ⟶ Qh.obj G) → (Qh.obj A ⟶ Qh.obj G) :=
  fun h => Qh.map (etaSp.app A) ≫ h

end StableAdams.GammaSpaceHomotopyTheory.GroupCompletionFunctor
