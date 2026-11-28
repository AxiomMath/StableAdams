module

public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.ComponentRank
public import StableAdams.AlgebraicTopology.GammaSpace.Graded.ComponentRank
public import StableAdams.AlgebraicTopology.GammaSpace.Graded.IntegerRank
public import StableAdams.AlgebraicTopology.GammaSpace.Graded.StableRank
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalIntegerRank

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1})

/-- The component grading used in May recognition agrees strictly with the original
zero-section grading, before passing to components. -/
theorem mayZeroSectionGammaRankHom_eq_gradeHom :
    mayZeroSectionGammaRankHom X = gradeHom (BGXX X).X.zeroGraded := by
  let Z := (BGXX X).X
  have retract := Z.zeroIncl_zeroProj
  have proj : Z.zeroIncl ≫ (piX X).base.f = (zeroIsoX X).hom := by
    rw [piX_eq_zeroProj, ← Category.assoc, retract, Category.id_comp]
  change (zeroIsoX X).hom ≫ gradeHom (BGX X).G = _
  rw [← proj, Category.assoc, gradeHom_natural (piX X).base]
  exact gradeHom_natural Z.zeroInclGraded

theorem mayZeroSectionGammaComponentRank_eq_componentRank :
    mayZeroSectionGammaComponentRank X = componentRank (BGXX X).X.zeroGraded := by
  funext a
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  unfold mayZeroSectionGammaComponentRank
  rw [mayZeroSectionGammaRankHom_eq_gradeHom]
  rfl

/-- Integral grading on the stable literal May row is an additive isomorphism. -/
def mayZeroSectionSpectrumIntegralRankEquiv :
    (mayZeroSectionGamma X).nabla.stableHomotopyGroup 0 ≃+ ℤ :=
  AddEquiv.ofBijective (gradingRank (BGXX X).X.zeroGraded)
    (gradingRank_bijective _ (mayZeroSectionGamma_isSpecial X)
      ((mayZeroSectionGammaComponentRank_eq_componentRank X) ▸ mayZeroSectionGammaComponentRank_bijective X))

end StableAdams.EvenPicardSpectrum
