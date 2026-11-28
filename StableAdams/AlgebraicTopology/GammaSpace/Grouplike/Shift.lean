module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.UnitHom
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Rectification
import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Shifted and parametrized grouplike Γ-spaces, universe-general

For a special grouplike Γ-space `A : GammaSpace.{u}` and a finite pointed set `S`, using the
universe-general level-zero delooping of
`StableAdams/AlgebraicTopology/GammaSpace/Grouplike/OmegaSpectrum.lean`:

* `shift_isGrouplike`: the shifted Γ-space `A_S` is grouplike;
* `unit_objectwise_weak_of_grouplike`: the unit `A(S ∧ 𝟏) ≅ ∇(A_S)₀ → (Q ∇ A_S)₀` is a weak
  equivalence;
* `unitG_weak`: the unit `A(S) → (Q ∇ A_S)₀` is a weak equivalence;
* `unitPi0Hom_bijective_of_grouplike`: the unit is bijective on components.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
open StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification
open StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition

/-- **The shifted Γ-space of a special grouplike Γ-space is grouplike** (any universe). -/
theorem shift_isGrouplike (A : GammaSpace.{u}) (hA : A.IsSpecial)
    (hg : CoherentGamma.IsGrouplike (spB A hA)) (S : FinPt) :
    CoherentGamma.IsGrouplike (spB (shift A S) (shift_isSpecial A hA S)) :=
  shift_isGrouplike_gen (spB A hA) hg S

/-- **The unit `A(S ∧ 𝟏) ≅ ∇(A_S)₀ → (Q ∇ A_S)₀` is a weak equivalence** for a special
grouplike `A : GammaSpace.{u}` and every finite pointed set `S`. -/
theorem unit_objectwise_weak_of_grouplike (A : GammaSpace.{u}) (hA : A.IsSpecial)
    (hg : CoherentGamma.IsGrouplike (spB A hA)) (S : FinPt) :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map (shift A S).nablaZeroIso.inv ≫
      PtSSet.toSSet.map ((Spectrum.qUnitNat.app (nablaFunctor.obj (shift A S))).f 0)) :=
  zeroSpace_qUnit_weak_of_grouplike (shift_isSpecial A hA S) (shift_isGrouplike A hA hg S)

/-- **For special grouplike `A : GammaSpace.{u}`, the unit `A(S) → (Q ∇ A_S)₀` is a weak
equivalence.** -/
theorem unitG_weak (A : GammaSpace.{u}) (hA : A.IsSpecial)
    (hg : CoherentGamma.IsGrouplike (spB A hA)) (S : FinPt) :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((unitG A).hom.app S)) := by
  have := isIso_smashRight_one S
  have : IsIso (sR A S) := by
    have h := Functor.map_isIso A.obj (FinPt.smashRight S (FinPt.of 1) 1)
    exact h
  exact (SSetW.isWeakEquivalence_of_isIso (PtSSet.toSSet.map (sR A S))).comp
    (unit_objectwise_weak_of_grouplike A hA hg S)

/-- **For special grouplike `A : GammaSpace.{u}`, the unit is bijective on components.** -/
theorem unitPi0Hom_bijective_of_grouplike (A : GammaSpace.{u}) (hA : A.IsSpecial)
    (hg : CoherentGamma.IsGrouplike (spB A hA)) :
    Function.Bijective (unitPi0Hom A hA) :=
  (unitG_weak A hA hg (FinPt.of 1)).bijective_mapπ₀

end StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum
