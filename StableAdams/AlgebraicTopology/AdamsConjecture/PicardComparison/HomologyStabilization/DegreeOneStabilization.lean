module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.GradeStabilization
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.DegreeZero
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HurewiczReduction.DegreeOneNaturality
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HurewiczReduction.FundamentalGroupStabilization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar StableAdams.McDuffSegalGroupCompletion
open StableAdams.ArithmeticFractureSquare.SimplicialModel
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev grade := mayZeroSectionGammaGradeFamily (X p) (unaryNatGrade (m+1))

private theorem connected : PathConnectedSpace (SSet.toTop.obj (grade p m)) := by
  have := originalMayUnaryFiber_components_subsingleton p (m+1)
  have hs : Subsingleton (grade p m).π₀ :=
    (originalMayGradeAugmentation_weak p (m+1)).bijective_mapπ₀.surjective.subsingleton
  rw [pathConnectedSpace_iff_zerothHomotopy]
  exact ⟨⟨ZerothHomotopy.mk (originalMayLiteralPositiveGradeMark p m)⟩,
    (piZeroRealizationEquiv _).injective.subsingleton⟩

private theorem forget_mark {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) {x : A} {y : B} (h : f x = y)
    (b : Function.Bijective (basedHomotopyGroupMap (N := Fin 1) f h)) :
    Function.Bijective (basedHomotopyGroupMap (N := Fin 1) f (x := x) rfl) := by
  subst y
  exact b

theorem originalMayLiteralPositiveGradeHOne_stabilize_isIso :
    IsIso (SSet.homologyMap (mayZeroSectionGammaGradeTensorMap (X p) (m+1)) liftedIntegerCoefficient 1) := by
  have := connected p m
  have := connected p (m+1)
  exact lifted_simplicial_homologyOne_isIso_of_piOne _ (originalMayLiteralPositiveGradeMark p m)
    (forget_mark _ (originalMayLiteralPositiveGradeMark_stabilize p m)
      (originalMayLiteralPositiveGradePiOne_stabilize_bijective p m))

end StableAdams.EvenPicardSpectrum.MayRectification
