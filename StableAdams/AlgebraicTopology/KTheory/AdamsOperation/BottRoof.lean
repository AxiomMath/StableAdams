module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottSpectrum.MappingCylinderRectification
public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.LineClass
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottSpectrum.NormalizedAdamsOperation
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottSpectrum.LocalizationMap
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottSpectrum.PLocalAdamsOperation
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MapStrictification
public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory HomotopicalAlgebra Matrix Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SpecRect
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

noncomputable section
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.KuXVp
set_option maxHeartbeats 2000000

/-- Telescope and rectification data specifying the classical operation underlying a Bott roof. -/
structure ClassicalBottRoof (p q : ℕ) where
  newton : C(Tel, Tel)
  power : C(Tel, Tel)
  bott : C(Grass 1 2 × Tel, Tel)
  newton_based : newton tb = tb
  power_based : power tb = tb
  left_based : ∀ x, bott (P0, x) = tb
  right_based : ∀ y, bott (y, tb) = tb
  represents_bott : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X]
    (F : C(X, Tel)), kzeroTelEquivS.symm (⟦bott.comp ((ContinuousMap.id (Grass 1 2)).prodMap F)⟧ :
      TCls (Grass 1 2 × X)) = bottExt (kzeroTelEquivS.symm (⟦F⟧ : TCls X))
  numerator : qSpec (XV bott left_based right_based (mP p) (mP_tb p)) ⟶
    XV (βq power bott) (βq_P power bott power_based left_based)
      (βq_T power bott power_based right_based) (mP p) (mP_tb p)
  denominator : qSpec (XV bott left_based right_based (mP p) (mP_tb p)) ⟶
    XV (βq power bott) (βq_P power bott power_based left_based)
      (βq_T power bott power_based right_based) (mP p) (mP_tb p)
  localization : qSpec (XI bott left_based right_based) ⟶ XV bott left_based right_based (mP p) (mP_tb p)
  localization_level : ∀ n, PtChain ((qCmp (XI bott left_based right_based)).f n ≫
    gSeq (mprod (mP p)) (mprod_tb (mP p) (mP_tb p)) n) (localization.f n)
  denominator_weak : IsStableWeakEquivalence denominator
  represents_newton : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X]
    (F : C(X, Tel)), (⟦newton.comp F⟧ : TCls X) = psiT q ⟦F⟧
  represents_power : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X]
    (F : C(X, Tel)), kzeroTelEquivS.symm (⟦power.comp F⟧ : TCls X) = q • kzeroTelEquivS.symm (⟦F⟧ : TCls X)
  numerator_level : ∀ n, PtChain ((qCmp _).f n ≫ gSeq (fun _ => newton) (fun _ => newton_based) n) (numerator.f n)
  denominator_level : ∀ n, PtChain ((qCmp _).f n ≫ gSeq (qpow power) (qpow_tb power power_based) n) (denominator.f n)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.KuXVp
