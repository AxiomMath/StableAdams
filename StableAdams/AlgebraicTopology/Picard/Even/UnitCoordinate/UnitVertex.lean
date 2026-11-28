module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.UnitVertex
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.StableLegs
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.FundamentalGroupUnits
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.SectionedFibrationClassification StableAdams.PicardFundamentalGroup StableAdams.PicardGammaSpace
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.AlgebraicPermutativeCategories
open StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

/-- The actual rank-zero unit vertex: the image of the arity-one basepoint simplex
`mayOperatorBarUnit` under the strict May→Picard lift at the unconditional May laws. -/
def mayUnitVertex (p : ℕ) [Fact p.Prime] : UnitMark p :=
  StableAdams.EvenPicardSpectrum.MayRectification.sphereMayOperatorBarPicardVertex p
    (StableAdams.EvenPicardSpectrum.MayRectification.originalMayStrictLaws p)
    (StableAdams.EvenPicardSpectrum.MayRectification.mayOperatorBarSimplex (singularLocalTwoSphere p)
      (mayOperatorBarUnit (singularLocalTwoSphere p)))
    (mayOperatorBarUnit_tag (singularLocalTwoSphere p))

/-- Its component is the unit of the actual component monoid: the checked
`nativeMayUnitVertex_picGamma` read through the injective `parametrizedComponents`. -/
theorem mayUnitVertex_component (p : ℕ) [Fact p.Prime] :
    letI := InvertibleComponents.componentMonoid
      (qP (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p))
      (InvertiblePresentation.properties (StableAdams.EvenPicardSpectrum.presentation p)
        (StableAdams.EvenPicardSpectrum.monoidalPresentation p)).1
      (InvertiblePresentation.properties (StableAdams.EvenPicardSpectrum.presentation p)
        (StableAdams.EvenPicardSpectrum.monoidalPresentation p)).2
    SSet.π₀.mk (mayUnitVertex p) = 1 := by
  apply (PicardSpectrum.parametrizedComponents (StableAdams.EvenPicardSpectrum.presentation p)
    (StableAdams.EvenPicardSpectrum.monoidalPresentation p)).injective
  rw [map_one]
  exact nativeMayUnitVertex_picGamma p (StableAdams.EvenPicardSpectrum.MayRectification.originalMayStrictLaws p)

end StableAdams.PLocalStableAdamsConjecture
