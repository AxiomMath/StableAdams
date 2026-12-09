module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.StabilizedComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.LowDegreeChains
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.MonoidBar
import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.Components
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.BFGamma StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.McDuffSegalGroupCompletion
open StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.Pi1Gen

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

private theorem sigma_injective {I : Type 1} (D : I → SSet.{1}) (i : I)
    (v : (D i) _⦋0⦌) : Function.Injective (SSet.mapπ₀ (sigι D i)) := by
  classical
  let r (j : I) : D j ⟶ D i := if h : j = i then eqToHom (congrArg D h) else SSet.const v
  let c := Cofan.mk (D i) r
  let t := (sigIsColimit D).desc c
  have ht : sigι D i ≫ t = 𝟙 _ := by
    exact ((sigIsColimit D).fac c ⟨i⟩).trans (by change r i = _; simp [r])
  intro x y h
  have e := congrArg (SSet.mapπ₀ t) h
  simpa only [← SSet.mapπ₀_comp_apply, ht, SSet.mapπ₀_id_apply] using e

/-- Each strict even half-rank fibre has at most one component. -/
theorem strictEvenRankUnaryFiber_components_subsingleton (z : ULift.{1} ℤ) :
    Subsingleton (strictEvenRankUnaryFiber p z).π₀ := by
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
  let e := strictEvenRankUnaryIso p
  apply sigma_injective (strictEvenRankUnaryFiber p) z x
  apply ((SSetW.isWeakEquivalence_of_isIso e.hom).bijective_mapπ₀).injective
  apply (strictEvenRankHalfRank_components_bijective p).injective
  apply congrArg SSet.π₀.mk
  change ((evalU (FinPt.of 1)).map (strictEvenRankHalfRank p)).app _ x.val =
    ((evalU (FinPt.of 1)).map (strictEvenRankHalfRank p)).app _ y.val
  let f := ((evalU (FinPt.of 1)).map (strictEvenRankHalfRank p)).app (op ⦋0⦌)
  change (f x.val : RankVec (FinPt.of 1)) = f y.val
  apply Subtype.ext
  funext t
  change Fin 2 at t
  fin_cases t
  · exact (f x.val).property.trans (f y.val).property.symm
  · exact ULift.ext (congrArg ULift.down (x.property.trans y.property.symm))

private abbrev X := singularLocalTwoSphere p

private theorem literal_components (k : ℕ) :
    Nonempty (mayZeroSectionGammaGradeFamily (X p) (unaryNatGrade k)).π₀ ∧
      Subsingleton (mayZeroSectionGammaGradeFamily (X p) (unaryNatGrade k)).π₀ := by
  let D := (selfEqRankMonoidAction (X p) k).actionCat
  let e := mayZeroSectionGammaRankMonoidBarIso (X p) k
  let v := D.singBase PUnit.unit (op ⦋0⦌)
  have hs : Subsingleton D.singNerve.π₀ := by
    constructor
    intro a b
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    apply congrArg SSet.π₀.mk
    apply (TopCat.toSSetObjEquiv (D.internalNerve.obj (op ⦋0⦌)) (op ⦋0⦌)).injective
    exact ContinuousMap.ext fun _ => ComposableArrows.ext₀ (Subsingleton.elim _ _ : (_ : PUnit.{2}) = _)
  exact ⟨⟨SSet.mapπ₀ e.hom (SSet.π₀.mk v)⟩,
    (SSetW.isWeakEquivalence_of_isIso e.hom).bijective_mapπ₀.surjective.subsingleton⟩

/-- Each actual rectified source fibre has a single component. -/
theorem originalMayUnaryFiber_components_subsingleton (k : ℕ) :
    Subsingleton (originalMayUnaryFiber p k).π₀ := by
  have := (literal_components p k).2
  exact (originalMayGradeAugmentation_weak p k).bijective_mapπ₀.injective.subsingleton

theorem originalMayStrictEvenUnaryFiberMap_components_bijective (k : ℕ) :
    Function.Bijective (SSet.mapπ₀ (originalMayStrictEvenUnaryFiberMap p k)) := by
  obtain ⟨hne, _⟩ := literal_components p k
  have haug := (originalMayGradeAugmentation_weak p k).bijective_mapπ₀
  have := originalMayUnaryFiber_components_subsingleton p k
  obtain ⟨a, _⟩ := haug.surjective hne.some
  have := strictEvenRankUnaryFiber_components_subsingleton p (ULift.up (k : ℤ))
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨a, Subsingleton.elim _ _⟩⟩

/-- The actual strict even fibre map induces an isomorphism in integral degree zero. -/
theorem originalMayStrictEvenUnaryFiberMap_homologyZero_isIso (k : ℕ) :
    IsIso (SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p k) liftedIntegerCoefficient 0) :=
  StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval.homologyZero_isIso_of_components_bijective _ _
    (originalMayStrictEvenUnaryFiberMap_components_bijective p k)

/-- In degree zero the geometric stabilization test holds already at each finite rank. -/
theorem originalMayStabilizedGradeHomology_zero_bijective :
    Function.Bijective (originalMayStabilizedGradeHomology p 0) := by
  apply (originalMay_gradeEventual_iff_bijective p 0).1
  let f := originalMayLiteralGradeComparison p 0
  have h (k : ℕ) : Function.Bijective (f.app k) := by
    apply (ConcreteCategory.isIso_iff_bijective _).1
    change IsIso ((originalMayGradeHomologyIso p k 0).inv ≫
      SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p k) liftedIntegerCoefficient 0)
    have := originalMayStrictEvenUnaryFiberMap_homologyZero_isIso p k
    infer_instance
  constructor
  · intro k y
    obtain ⟨x, hx⟩ := (h k).surjective y
    exact ⟨k, le_rfl, x, by simpa using hx.symm⟩
  · intro k x x' he
    exact ⟨k, le_rfl, congrArg _ ((h k).injective he)⟩

end StableAdams.EvenPicardSpectrum.MayRectification
