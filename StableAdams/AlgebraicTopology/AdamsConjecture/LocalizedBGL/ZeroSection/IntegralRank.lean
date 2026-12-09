module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.UniverseLift.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.GradeUniverseLift
public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.FiberComparison
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.HomotopyCategory
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma
open StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

def zeroSpectrumIntegralRank (G : GradedGamma.{1}) : G.E.nabla ⟶ liftedIntegerGamma.nabla :=
  GammaSpace.nablaMap (gradeHom G ≫ natGradeLiftIso.hom ≫ liftedLegacyNatToInt)

theorem zeroSpectrumIntegralRank_natural {G H : GradedGamma.{1}} (g : GradedHom G H) :
    GammaSpace.nablaMap g.f ≫ zeroSpectrumIntegralRank H = zeroSpectrumIntegralRank G := by
  change nablaFunctor.map g.f ≫
      nablaFunctor.map (gradeHom H ≫ natGradeLiftIso.hom ≫ liftedLegacyNatToInt) =
    nablaFunctor.map (gradeHom G ≫ natGradeLiftIso.hom ≫ liftedLegacyNatToInt)
  rw [← nablaFunctor.map_comp, ← Category.assoc, gradeHom_natural]

theorem liftedBLocRank_eq (p : ℕ) [Fact p.Prime] :
    gradeHom (liftedBLocGraded p) ≫ natGradeLiftIso.hom =
    gammaULMap (StableAdams.AlgebraicPermutativeCategories.RankLocal.bRank (pUFunctor.{0} p)) := by
  apply ObjectProperty.hom_ext
  exact NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    Pointed.Hom.ext (funext fun _ => rfl)))

private theorem liftedLegacyNatToInt_eq :
    liftedLegacyNatToInt = gammaULMap natToInt := rfl

theorem liftedBLocIntegralRank_eq (p : ℕ) [Fact p.Prime] :
    (nablaULIso (StableAdams.AlgebraicPermutativeCategories.RankLocal.BLoc (pUFunctor.{0} p))).hom ≫
        zeroSpectrumIntegralRank (liftedBLocGraded p) =
      spectrumUL.map (StableAdams.AlgebraicPermutativeCategories.RankLocal.buLocToHZ (pUFunctor.{0} p)) ≫
        (nablaULIso (gammaSpace ℤ)).hom := by
  have h :
      gradeHom (liftedBLocGraded p) ≫ natGradeLiftIso.hom ≫ liftedLegacyNatToInt =
        gammaULMap (StableAdams.AlgebraicPermutativeCategories.RankLocal.bRank (pUFunctor.{0} p) ≫ natToInt) := by
    rw [← Category.assoc, liftedBLocRank_eq p, liftedLegacyNatToInt_eq]
    apply ObjectProperty.hom_ext
    exact NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
      Pointed.Hom.ext (funext fun _ => rfl)))
  rw [zeroSpectrumIntegralRank, h]
  exact (nablaULIso_natural (StableAdams.AlgebraicPermutativeCategories.RankLocal.bRank (pUFunctor.{0} p) ≫ natToInt)).symm

theorem zeroSpectrumLeg_weak {G H : GradedGamma.{1}} (g : GradedHom G H)
    (h : GammaSpace.IsLevelWeakEquivalence g.f.hom) :
    Spectrum.IsLevelWeakEquivalence (GammaSpace.nablaMap g.f) :=
  StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.nabla_isLevelWeakEquivalence g.f h

end StableAdams.ArithmeticFractureSquare.Coherent
