module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.UniversalProperty
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.Connected
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.HammockPiZero

@[expose] public section

/-!
# The homotopy category `Ho` and the component category `π₀ C` of special Γ-spaces

For the coherent model `SpecialGamma.{u}` in any universe:

* the homotopy category `Ho = W⁻¹ SpecialGamma.{u}` with its localization functor `Qh`, and the
  precomposition map `precompHo A G : Ho(Q G_A^s, Q G) → Ho(Q A, Q G)`, `h ↦ Q u_A ≫ h`;
* the component category `P0 = π₀ C` of the hammock simplicial localization, with the functor `H0c`,
  the comparison `phi` to `Ho` on morphisms and the precomposition map `precompPi0`;
* `NablaUnitLevelOne A`: the level-one bar statement, that `∇((u_A)_𝟏)₁` is a weak equivalence;
  `levelOne_iff_stable_one`: it holds iff `∇` of the unit at `𝟏` is a stable weak equivalence.
-/

open CategoryTheory Limits

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0
open StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification
open StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition
open StableAdams.GammaSpaceHomotopyTheory.GroupCompletionFunctor hiding Ho Qh precompHo H0c P0 phi precompPi0
open StableAdams.GammaSpaceHomotopyTheory.PositiveLevelStableEquivalence

/-! ### The homotopy category -/

/-- The homotopy category `W⁻¹ SpecialGamma` of the coherent model. -/
abbrev Ho : Type (u + 1) := (W.{u}).Localization

/-- The localization functor. -/
abbrev Qh : SpecialGamma.{u} ⥤ Ho := (W.{u}).Q

/-- The precomposition map `Ho(Q G_A^s, Q G) → Ho(Q A, Q G)`, `h ↦ Q u_A ≫ h`. -/
abbrev precompHo (A G : SpecialGamma.{u}) :
    (Qh.obj (Lsp.obj A) ⟶ Qh.obj G) → (Qh.obj A ⟶ Qh.obj G) :=
  fun h => Qh.map (etaSp.app A) ≫ h

/-! ### Components -/

/-- The component category `π₀ C` of the hammock simplicial localization. -/
abbrev P0 : Type (u + 1) := Pi0 W.{u}

/-- `SpecialGamma ⥤ π₀ C`. -/
abbrev H0c : SpecialGamma.{u} ⥤ P0 := H0 W.{u}

/-- `toLoc` on `π₀ C(X, Y) → Ho(Q X, Q Y)`. -/
abbrev phi (X Y : SpecialGamma.{u}) : (H0c.obj X ⟶ H0c.obj Y) → (Qh.obj X ⟶ Qh.obj Y) :=
  fun h => (toLoc W.{u}).map h

/-- Precomposition with `[u_A]` on `π₀ C`. -/
abbrev precompPi0 (A G : SpecialGamma.{u}) :
    (H0c.obj (Lsp.obj A) ⟶ H0c.obj G) → (H0c.obj A ⟶ H0c.obj G) :=
  fun h => H0c.map (etaSp.app A) ≫ h

/-! ### The level-one bar statement -/

/-- The level-one bar statement: `∇((u_A)_𝟏)₁ : ∇(A_𝟏)₁ → ∇((G_A^s)_𝟏)₁` is a weak equivalence. -/
def NablaUnitLevelOne (A : SpecialGamma.{u}) : Prop :=
  SSetW.IsWeakEquivalence (PtSSet.toSSet.map
    ((nablaFunctor.map (shiftNat (unitG A.obj) (FinPt.of 1))).f 1))

/-- The level-one statement is equivalent to stable invariance of `∇` at `𝟏`. -/
theorem levelOne_iff_stable_one (A : SpecialGamma.{u}) :
    NablaUnitLevelOne A ↔ Spectrum.IsStableWeakEquivalence
      (nablaFunctor.map (shiftNat (unitG A.obj) (FinPt.of 1))) :=
  (stable_one_iff_level_one A).symm

end StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum
