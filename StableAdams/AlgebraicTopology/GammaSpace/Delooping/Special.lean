module

public import StableAdams.AlgebraicTopology.GammaSpace.Delooping.Defs
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.UnitHom
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.HomotopyCategory
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.Connected
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The bar Γ-space and the stage-one Γ-space are special and grouplike

For special `A`:

* `Bar_isSpecial`: `B_A(T) = ∇(A_T)₁` is special (the Segal map is `∇(σ) ≫ τ` at level `1`,
  `sig_weak`, `tau_levelWeak`);
* `Bar_isGrouplike`: `B_A` is grouplike, since `|B_A(𝟏)|` is path-connected (`∇(A_𝟏)₁` has one
  vertex);
* `G1_isSpecial`, `G1_isGrouplike`: `Ω̃ B_A` is special and grouplike, transported along the
  objectwise weak map `ι : Ω̃ B_A ⟶ G_A^s` (`GAs_isSpecial`, `GAs_isGrouplike`).
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.DeloopingAssemblyMap

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition
 StableAdams.GammaSpaceHomotopyTheory.PositiveLevelStableEquivalence StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum

/-- The level-`1` product fan of `∏ ∇ A_𝟏` is the Segal target of `B_A`. -/
lemma segalMap_Bar_eq (A : GammaSpace.{u}) (n : ℕ) :
    (Bar A).segalMap n = toSSet.map ((nablaFunctor.map (sig A n) ≫ tau A n).f 1) ≫
      toPow (spFan A n 1) := by
  ext K x
  funext i
  change ((GammaSpace.nablaLevelMap (shiftMap A (FinPt.proj n i)) 1).app K).toFun x =
    ((nablaFunctor.map (sig A n) ≫ tau A n ≫
      Pi.π (fun _ : Fin n => nablaFunctor.obj (shift A (FinPt.of 1))) i).f 1 |>.app K).toFun x
  rw [tau, Pi.lift_comp_π, ← Functor.map_comp, sig, Pi.lift_comp_π]
  rfl

/-- **`B_A` is special** for special `A`. -/
theorem Bar_isSpecial (A : GammaSpace.{u}) (hA : A.IsSpecial) : (Bar A).IsSpecial := fun n => by
  have hn : SSetW.IsWeakEquivalence (toSSet.map ((nablaFunctor.map (sig A n) ≫ tau A n).f 1)) := by
    rw [Spectrum.comp_f, Functor.map_comp]
    exact (nabla_isLevelWeakEquivalence (sig A n) (sig_weak A n hA) 1).comp (tau_levelWeak A n 1)
  have := isIso_toPow (spFan_isLimit A n 1)
  rw [segalMap_Bar_eq]
  exact hn.comp (SSetW.isWeakEquivalence_of_isIso (toPow (spFan A n 1)))

/-- `|B_A(𝟏)|` is path-connected. -/
lemma Bar_connected (A : GammaSpace.{u}) :
    Subsingleton (ZerothHomotopy |toSSet.obj ((Bar A).obj.obj (FinPt.of 1))|) :=
  nabla_connected (shift A (FinPt.of 1)) 1 le_rfl

/-- A special Γ-space with path-connected `|B(𝟏)|` is grouplike. -/
lemma isGrouplike_of_connected (X : SpecialGamma.{u})
    (h : Subsingleton (ZerothHomotopy |toSSet.obj (X.obj.obj.obj (FinPt.of 1))|)) :
    IsGrouplike X := fun a => by
  rw [Subsingleton.elim a 1]
  exact isUnit_one

/-- `ι` as an objectwise weak map. -/
theorem iotaG_levelWeak (A : GammaSpace.{u}) (hA : A.IsSpecial) :
    GammaSpace.IsLevelWeakEquivalence (iotaG A).hom :=
  fun S => iotaG_weak A hA S

/-- **`Ω̃ B_A` is special** for special `A`. -/
theorem G1_isSpecial (A : GammaSpace.{u}) (hA : A.IsSpecial) : (G1 A).IsSpecial :=
  (GammaSpace.isSpecial_iff_of_isLevelWeakEquivalence (iotaG A).hom (iotaG_levelWeak A hA)).2
    (GAs_isSpecial A hA)

/-- `ι` as a map of special Γ-spaces. -/
def iotaSp (A : GammaSpace.{u}) (hA : A.IsSpecial) :
    (⟨G1 A, G1_isSpecial A hA⟩ : SpecialGamma.{u}) ⟶ gasSp A hA :=
  ObjectProperty.homMk (iotaG A)

end StableAdams.GammaSpaceHomotopyTheory.DeloopingAssemblyMap
