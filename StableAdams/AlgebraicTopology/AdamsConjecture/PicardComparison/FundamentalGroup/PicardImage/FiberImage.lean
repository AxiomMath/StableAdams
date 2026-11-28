module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Monoid
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.SectionDiagram
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.FiberImage
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.PicardCoreFactorization
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev d₁ := op ⦋1⦌
private abbrev Y (p : ℕ) := specY (WJp p)
private abbrev localize (p : ℕ) := ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)

set_option maxHeartbeats 1000000 in
private def retainedFibreSimplex (p : ℕ) [Fact p.Prime] (b : CoCart.FinS.{1})
    (x : (PicardRelativeCore.total (presentation p) (monoidalPresentation p)) _⦋1⦌)
    (s : ((Y p).obj b) _⦋1⦌)
    (hs : (InvertiblePresentation.inclusion (presentation p) (monoidalPresentation p)).app d₁ x =
      (fiberIncl (Y p) b).app d₁ s) :
    (CommaRect.Eb (picardCoreProjection p) b : SSet.{1}) _⦋1⦌ := by
  let q := picardCoreProjection p
  let i := InvertiblePresentation.inclusion (presentation p) (monoidalPresentation p)
  have hq : q.app d₁ x = (SSet.const (X := (Y p).obj b) (CommaRect.bv b)).app d₁ s := by
    calc
      q.app d₁ x = (proj (Y p)).app d₁ (i.app d₁ x) :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (InvertiblePresentation.inclusion_over (presentation p) (monoidalPresentation p)) d₁) x).symm
      _ = (proj (Y p)).app d₁ ((fiberIncl (Y p) b).app d₁ s) := congrArg _ hs
      _ = _ := ConcreteCategory.congr_hom (NatTrans.congr_app (fiberIncl_mem (Y := Y p) b) d₁) s
  refine ⟨x, ?_⟩
  change q.app d₁ x ∈ (SSet.Subcomplex.range (SSet.yonedaEquiv.symm (CommaRect.bv b) :
    (Δ[0] : SSet.{1}) ⟶ CoCart.NFin.{1})).obj d₁
  rw [hq]
  exact ContrFiber.const_mem_range _

section

variable (p : ℕ) [Fact p.Prime] (J : Vec 1)
  (g : GK (rankOneFactors (singularLocalTwoSphere p) J))
  (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p))

private abbrev X (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p
private abbrev s := mayF4BarEdge (X p) J g
private abbrev edge₀ := mayF4InitialSubdivisionEdge (X p) J g
private abbrev edge₁ := mayF4SubdivisionEdge (X p) J g
private abbrev R := sphereMayOperatorBarPicardOver p h

private abbrev e₀ := mayOperatorBarGrothArrowAt (X p) (SimplexCategory.δ (n := 0) 1) (s p J g)
private abbrev e₁ := mayOperatorBarGrothArrowAt (X p) (SimplexCategory.δ (n := 0) 0) (s p J g)

abbrev nativeF4InitialLocalizedSimplex : ((Y p).obj (CoCart.pt 1)) _⦋1⦌ :=
  ((localize p).app (CoCart.pt 1)).app d₁ (ComposableArrows.mk₁ (e₀ p J g).fiber)
abbrev nativeF4TerminalLocalizedSimplex : ((Y p).obj (CoCart.pt 1)) _⦋1⦌ :=
  ((localize p).app (CoCart.pt 1)).app d₁ (ComposableArrows.mk₁ (e₁ p J g).fiber)

set_option maxHeartbeats 1000000 in
theorem mayF4InitialRightAmbient :
    (InvertiblePresentation.inclusion (presentation p) (monoidalPresentation p)).app d₁
        ((R p h).left.app d₁ (edge₀ p J g)) =
      (fiberIncl (Y p) (CoCart.pt 1)).app d₁ (nativeF4InitialLocalizedSimplex p J g) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (sphereMayOperatorBarPicardOver_inclusion p h) d₁)
    (edge₀ p J g)).trans (mayF4InitialFiberImage (X p) J g p h)

set_option maxHeartbeats 1000000 in
theorem mayF4TerminalRightAmbient :
    (InvertiblePresentation.inclusion (presentation p) (monoidalPresentation p)).app d₁
        ((R p h).left.app d₁ (edge₁ p J g)) =
      (fiberIncl (Y p) (CoCart.pt 1)).app d₁ (nativeF4TerminalLocalizedSimplex p J g) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (sphereMayOperatorBarPicardOver_inclusion p h) d₁)
    (edge₁ p J g)).trans (mayF4TerminalFiberImage (X p) J g p h)

set_option maxHeartbeats 1000000 in
def mayF4RightFibreInitial : (CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1) : SSet.{1}) _⦋1⦌ :=
  retainedFibreSimplex p (CoCart.pt 1) ((R p h).left.app d₁ (edge₀ p J g))
    (nativeF4InitialLocalizedSimplex p J g) (mayF4InitialRightAmbient p J g h)

set_option maxHeartbeats 1000000 in
def mayF4RightFibreTerminal : (CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1) : SSet.{1}) _⦋1⦌ :=
  retainedFibreSimplex p (CoCart.pt 1) ((R p h).left.app d₁ (edge₁ p J g))
    (nativeF4TerminalLocalizedSimplex p J g) (mayF4TerminalRightAmbient p J g h)

theorem mayF4RightFibreInitial_val :
    (mayF4RightFibreInitial p J g h).val = (R p h).left.app d₁ (edge₀ p J g) := rfl

theorem mayF4RightFibreTerminal_val :
    (mayF4RightFibreTerminal p J g h).val = (R p h).left.app d₁ (edge₁ p J g) := rfl

end

end StableAdams.EvenPicardSpectrum.MayRectification
