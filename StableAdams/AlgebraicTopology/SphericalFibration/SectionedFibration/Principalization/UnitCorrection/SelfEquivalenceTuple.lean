module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashTensor
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Monoid
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.MonoidContinuity
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection

def selfEqHom {Y : Type u} [TopologicalSpace Y] {y₀ : Y}
    (g : SEq y₀) : Hom.{u} Y Y :=
  WithGeneratedByTopology.equiv (StableAdams.SectionedFibrationClassification.RigidMap.hk g)

theorem selfEqHom_apply {Y : Type u} [TopologicalSpace Y] {y₀ : Y}
    (g : SEq y₀) (y : Y) : selfEqHom g y = sv g y := rfl

theorem continuous_selfEqHom {Y : Type u} [TopologicalSpace Y] {y₀ : Y} :
    Continuous (selfEqHom (y₀ := y₀)) :=
  WithGeneratedByTopology.continuous_equiv.comp StableAdams.SectionedFibrationClassification.RigidMap.continuous_hk

theorem selfEqHom_pointed {Y : Type u} [TopologicalSpace Y]
    [IsGeneratedBy tests.{u} Y] {y₀ : Y} (g : SEq y₀) :
    IsPtdHE (toCM (selfEqHom g)) y₀ y₀ :=
  ⟨sv_base g, sv_heq g⟩

def tupleGK {n : ℕ} (Yf : CWFactors.{u} n) (g : ∀ i, SEq (Yf.y₀ i)) : GK Yf :=
  WithGeneratedByTopology.equiv.symm
    ⟨fun i ↦ selfEqHom (g i), fun i ↦ selfEqHom_pointed (g i)⟩

theorem tupleGK_apply {n : ℕ} (Yf : CWFactors.{u} n)
    (g : ∀ i, SEq (Yf.y₀ i)) (i : Fin n) (y : Yf.Y i) :
    gt (tupleGK Yf g) i y = sv (g i) y := rfl

theorem continuous_tupleGK {n : ℕ} (Yf : CWFactors.{u} n) :
    Continuous fun g : StableAdams.SectionedFibrationClassification.KSpace (∀ i, SEq (Yf.y₀ i)) ↦ tupleGK Yf g := by
  apply StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp
  apply Continuous.subtype_mk
  have hv : Continuous fun g : StableAdams.SectionedFibrationClassification.KSpace (∀ i, SEq (Yf.y₀ i)) ↦
      (show (∀ i, SEq (Yf.y₀ i)) from g) := continuous_kspace_val
  exact continuous_pi fun i ↦ continuous_selfEqHom.comp ((continuous_apply i).comp hv)

theorem tupleGK_one {n : ℕ} (Yf : CWFactors.{u} n) :
    tupleGK Yf (fun _ ↦ 1) = 1 := by
  apply WithGeneratedByTopology.equiv.injective
  apply Subtype.ext
  funext i
  exact DFunLike.ext _ _ fun _ ↦ rfl

theorem tupleGK_mul {n : ℕ} (Yf : CWFactors.{u} n)
    (g h : ∀ i, SEq (Yf.y₀ i)) :
    tupleGK Yf (fun i ↦ g i * h i) = tupleGK Yf g * tupleGK Yf h := by
  apply WithGeneratedByTopology.equiv.injective
  apply Subtype.ext
  funext i
  exact DFunLike.ext _ _ fun _ ↦ rfl

end StableAdams.PrincipalizationUnitCorrection
