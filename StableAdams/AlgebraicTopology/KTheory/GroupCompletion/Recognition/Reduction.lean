module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Spectrum
public import StableAdams.AlgebraicTopology.GammaSpace.Special
public import StableAdams.AlgebraicTopology.GammaSpace.Special.PiZeroMonoid
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.PositiveOmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.StableIffLevelEquivalence
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Components
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Recognition of the actual stable unit `sUnitSpec : kuGeom ⟶ sku`: the formal reductions

Universe `0` (the concrete models).

* **`kSp`, `sSp`**: `KGeom` and `sGamma` as special Γ-spaces; **`sSp_grouplike`**: `sGamma` is grouplike in the
  canonical sense (from `sGamma_grouplike`);
* **`sUnitSpec_stable_iff_pos`**: since `∇KGeom` and `∇sGamma` are positive `Ω`-spectra
  (`nabla_isPositiveOmegaSpectrum`), the actual `sUnitSpec = ∇(unitΓ)` is a stable weak equivalence iff it is a weak
  equivalence in every level `n ≥ 1` (`isStableWeak_iff_levelWeak_pos`).
-/

noncomputable section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

/-- `KGeom` as a special Γ-space. -/
abbrev kSp : SpecialGamma.{0} := ⟨KGeom, KGeom_isSpecial⟩

/-- `sGamma` as a special Γ-space. -/
abbrev sSp : SpecialGamma.{0} := ⟨sGamma, sGamma_isSpecial⟩

/-- **The two component monoids agree**: the canonical `pMul` is the product of `GammaSpace.piZeroCommMonoid`. -/
theorem pMul_eq_piZeroMul (A : SpecialGamma.{0}) (a b : (lev A 1).π₀) :
    pMul A a b = (GammaSpace.piZeroCommMonoid A.obj A.property).mul a b := by
  obtain ⟨c, hc⟩ := (segπ₀ A).surjective (a, b)
  induction c using SSet.π₀.rec with | mk x => ?_
  rw [pMul_spec A hc]
  rw [segπ₀_mk] at hc
  exact (GammaSpace.piZeroCommMonoid_mul_eq (B := A.obj) A.property x (congrArg Prod.fst hc)
    (congrArg Prod.snd hc)).symm

/-- **`sGamma` is grouplike** in the canonical sense. -/
theorem sSp_grouplike : IsGrouplike sSp := by
  rw [isGrouplike_iff]
  intro a
  obtain ⟨b, hb⟩ := sGamma_grouplike (piZeroEquiv sSp a)
  refine ⟨(piZeroEquiv sSp).symm b, (piZeroEquiv sSp).injective ?_⟩
  rw [piZeroEquiv_mul, Equiv.apply_symm_apply]
  change pMul sSp _ _ = (piZeroEquiv sSp) ((piZeroEquiv sSp).symm (SSet.π₀.mk (basepoint sSp)))
  rw [Equiv.apply_symm_apply, pMul_eq_piZeroMul]
  exact hb

/-- **The actual stable unit is a stable weak equivalence iff it is weak in every positive level.** -/
theorem sUnitSpec_stable_iff_pos : Spectrum.IsStableWeakEquivalence sUnitSpec ↔
    ∀ n, 1 ≤ n → SSetW.IsWeakEquivalence (PtSSet.toSSet.map (sUnitSpec.f n)) :=
  PositiveLevelStableEquivalence.isStableWeak_iff_levelWeak_pos (nabla_isPositiveOmegaSpectrum KGeom KGeom_isSpecial)
    (nabla_isPositiveOmegaSpectrum sGamma sGamma_isSpecial) sUnitSpec

/-- The actual unit as a map of special Γ-spaces. -/
abbrev unitSp : kSp ⟶ sSp := ObjectProperty.homMk unitΓ

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
