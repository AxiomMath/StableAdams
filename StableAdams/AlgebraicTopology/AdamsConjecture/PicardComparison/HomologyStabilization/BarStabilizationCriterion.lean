module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.HomotopyGroups
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.FiniteRankCriterion
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.BarHomotopyRange
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.LocalSphere.Pi1Stabilization
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar
open StableAdams.LocalizedTwoSphere.PositiveBar StableAdams.McDuffSegalGroupCompletion StableAdams.ConnectiveComplexKTheory.ContData
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime]
private abbrev X := singularLocalTwoSphere p
private abbrev step (m : ℕ) := RestrictedEndRoofComparison.rz (selfEqRankMonoidBarTensor (X p) (m+1)).singNerveMap
private abbrev mark (m : ℕ) := positiveBasepoint (SM (X p) (m+1)) kcont_mul_seq
private abbrev D (q : ℕ) := mayZeroSectionGammaGradeSeq (X p) ⋙ SSet.homologyFunctor liftedIntegerCoefficient q
private abbrev positiveStep (m j : ℕ) := basedHomotopyGroupMap (N := Fin (j+2)) (step p m)
  (selfEqRankMonoidBarStep_mark (X p) (m+1))

private theorem unbased_bijective {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) {a : A} {b : B} (h : f a = b) {n : ℕ}
    (hf : Function.Bijective (basedHomotopyGroupMap (N := Fin n) f h)) :
    Function.Bijective (homotopyGroupMap (Fin n) f a) := by
  subst b
  convert hf using 1
  funext v
  induction v using Quotient.inductionOn with | h u => rfl

theorem originalMayLiteralGradeHomology_isIso_of_positiveBarSteps (m q : ℕ)
    (higher : ∀ j < q, Function.Bijective (positiveStep p m j)) :
    IsIso (SSet.homologyMap (mayZeroSectionGammaGradeTensorMap (X p) (m+1)) liftedIntegerCoefficient q) := by
  have allPi (i : ℕ) (hi : i ≤ q) : Function.Bijective (homotopyGroupMap (Fin (i+1)) (step p m) (mark p m)) := by
    cases i with
    | zero => exact unbased_bijective _ _ (originalMayPositiveBarPiOne_stabilize_bijective p m)
    | succ j => exact unbased_bijective _ _ (higher j (by omega))
  exact originalMayLiteralGradeHomology_isIso_of_barRange p (m+1) q (mark p m)
    (fun i hi => allPi i hi.le) (allPi q le_rfl).surjective

theorem originalMayPositiveGradeHomology_colimit_isIso_of_positiveBarSteps (m q : ℕ)
    (higher : ∀ n ≥ m, ∀ j < q, Function.Bijective (positiveStep p n j)) :
    IsIso (colimit.ι (D p q) (m+1)) := by
  apply originalMayGrade_colimit_isIso_of_step
  intro k hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact originalMayLiteralGradeHomology_isIso_of_positiveBarSteps p n q (higher n (by omega))

end StableAdams.EvenPicardSpectrum.MayRectification
