module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.MayGammaSpaceEdge
import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The label isomorphism on the original May simplex of a frame

Kitchloo, proof of Theorem 5.12 (the map of the stabilization
stages), together with the generator calculation of Theorem 5.11 and its proof.

For a frame `g : GK (rankOneFactors X J)`, `J : Vec 1`, of arbitrary rank,
`mayZeroSectionLabelIso_mayF4OriginalZeroSimplex` evaluates the label isomorphism `mayZeroSectionLabelIso X`
on the original May simplex `mayF4OriginalZeroSimplex X J g`: it is the graded projection `piX X`
applied to the underlying simplex.
-/

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree
open StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.BFGamma StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.GammaHom

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev d₁ := op ⦋1⦌
private abbrev one := FinPt.of 1
private abbrev unary := evalU (FinPt.of 1)

/-! ### The grade of the original May simplex of a frame -/

section Grade

variable (X : PtSSet.{1}) (J : Vec 1) (g : GK (rankOneFactors X J))

/-- The label isomorphism on the original May simplex is the graded projection `piX`. -/
theorem mayZeroSectionLabelIso_mayF4OriginalZeroSimplex :
    (((mayZeroSectionLabelIso X).hom.hom.app one).app d₁).toFun (mayF4OriginalZeroSimplex X J g) =
      ap (piX X).base.f 1 d₁ (mayF4OriginalZeroSimplex X J g).1 := by
  have hz := congrArg (fun ψ : (BGXX X).G.E ⟶ (BGX X).G.E =>
    ap ψ 1 d₁ (mayF4OriginalZeroSimplex X J g).1) (piX_eq_zeroProj X)
  refine Eq.trans ?_ hz.symm
  change _ = (((zeroIsoX X).hom.hom.app one).app d₁).toFun
      ⟨(BGXX X).X.zeroProjVal 1 d₁ (mayF4OriginalZeroSimplex X J g).1, _⟩
  exact (congrArg (((zeroIsoX X).hom.hom.app one).app d₁).toFun
    (Subtype.ext ((BGXX X).X.zeroProjVal_of_inZero 1 d₁ (mayF4OriginalZeroSimplex X J g).2))).symm

end Grade

variable (p : ℕ) [Fact p.Prime] (J : Vec 1)
  (g : GK (rankOneFactors (singularLocalTwoSphere p) J))

private abbrev Xp (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p

end StableAdams.EvenPicardSpectrum.MayRectification
