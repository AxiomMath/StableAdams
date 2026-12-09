module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ZeroSpaceLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ZeroSpaceLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.RankOneComponent
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.GradeSequence
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.StabilizationFundamentalGroup

@[expose] public section

/-! The two actual lower comparisons of the unary sphere bar on fundamental groups. -/

open CategoryTheory Limits Simplicial Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison
open StableAdams.SectionedFibrationClassification.CBar StableAdams.EvenPicardSpectrum StableAdams.EvenPicardSpectrum.MayRectification
open StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero StableAdams.RankOneFiberDegree

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace StableAdams.PLocalStableAdamsConjecture

open private sphereBar from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
open private barMark from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ZeroSpaceLoop
open private rankOneSet literalOmega from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.RankOneComponent

variable (p : ℕ) [Fact p.Prime]

local notation "X" => singularLocalTwoSphere p
local notation "D" => mayZeroSectionGammaGradeSeq X

private abbrev chart := (mayZeroSectionGammaRankMonoidBarIso X 1).hom
private abbrev stabilized := SSet.toTop.obj (colimit D)
private abbrev gradeMark := originalMayLiteralPositiveGradeMark p 0
private abbrev stableMark := rz (colimit.ι D 1) (gradeMark p)

/-- The actual map from the unary sphere bar to the realized simplicial grade colimit. -/
def placRankOneSphereBarToLiteralGradeColimit :
    C(SSet.toTop.obj (sphereBar p), stabilized p) :=
  rz (chart p ≫ colimit.ι D 1)

private theorem gradeColimit_apply (z : SSet.toTop.obj (sphereBar p)) :
    placRankOneSphereBarToLiteralGradeColimit p z = rz (colimit.ι D 1) (rz (chart p) z) :=
  (rz_comp_apply (chart p) (colimit.ι D 1) z).symm

theorem placRankOneSphereBarToLiteralGradeColimit_mark :
    placRankOneSphereBarToLiteralGradeColimit p (barMark p) = stableMark p :=
  gradeColimit_apply p _

private theorem fundamentalGroup_map_bijective_of_based {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) {a : A} {b : B} (h : f a = b)
    (hπ : Function.Bijective (basedHomotopyGroupMap (N := Fin 1) f h)) :
    Function.Bijective (FundamentalGroup.map f a) := by
  subst b
  let e := HomotopyGroup.pi1MulEquivFundamentalGroup (x := a)
  let d := HomotopyGroup.pi1MulEquivFundamentalGroup (x := f a)
  have hc (z : HomotopyGroup (Fin 1) A a) :
      FundamentalGroup.map f a (e z) = d (basedHomotopyGroupMap f rfl z) := by
    induction z using Quotient.inductionOn
    rfl
  have hF : FundamentalGroup.map f a = d ∘ basedHomotopyGroupMap f rfl ∘ e.symm := by
    funext z
    exact (congrArg (FundamentalGroup.map f a) (e.apply_symm_apply z).symm).trans (hc (e.symm z))
  rw [hF]
  exact d.bijective.comp (hπ.comp e.symm.bijective)

/-- The actual colimit inclusion of the unary sphere bar induces an
isomorphism on the ordinary fundamental group at its mark. -/
theorem placRankOneSphereBarToLiteralGradeColimit_onPiOne_bijective :
    Function.Bijective
      (FundamentalGroup.map (placRankOneSphereBarToLiteralGradeColimit p) (barMark p)) := by
  let f := rz (chart p)
  let g := rz (colimit.ι D 1)
  have hf : f (barMark p) = gradeMark p := rfl
  let hg := psiFrameLabel_literalGradeColimit_mark p 0
  have hfπ : Function.Bijective (basedHomotopyGroupMap (N := Fin 1) f hf) :=
    bijective_basedHomotopyGroupMap _ _ ((IsWeakHomotopyEquivalence.of_homeomorph
      (TopCat.homeoOfIso (SSet.toTop.mapIso (mayZeroSectionGammaRankMonoidBarIso X 1)))).2 0 (barMark p))
  apply fundamentalGroup_map_bijective_of_based _ (placRankOneSphereBarToLiteralGradeColimit_mark p)
  have hc := funext (basedHomotopyGroupMap_eq_comp (N := Fin 1) _ g f
    (gradeColimit_apply p) (placRankOneSphereBarToLiteralGradeColimit_mark p) hf hg)
  rw [hc]
  exact (originalMayLiteralGradeColimitPiOneInclusion_bijective p 0).comp hfπ

private def gradeColimitPiOne :=
  MulEquiv.ofBijective (FundamentalGroup.map (placRankOneSphereBarToLiteralGradeColimit p) (barMark p))
    (placRankOneSphereBarToLiteralGradeColimit_onPiOne_bijective p)

/-- The based comparison of the two target groups uses their actual unary sphere-bar maps. -/
def placLiteralGradeColimitPiOneToLiteralOmega :
    FundamentalGroup _ (placRankOneSphereBarToLiteralGradeColimit p (barMark p)) ≃*
      FundamentalGroup _ (placRankOneSphereBarToLiteralOmegaRankOne p (barMark p)) :=
  (gradeColimitPiOne p).symm.trans (placRankOneSphereBarToLiteralOmegaRankOne_piOneEquiv p (barMark p))

/-- The two actual maps out of the marked unary sphere bar commute with
the comparison on every ordinary loop class. -/
theorem placLiteralGradeColimitPiOneToLiteralOmega_map (v : FundamentalGroup _ (barMark p)) :
    placLiteralGradeColimitPiOneToLiteralOmega p
      (FundamentalGroup.map (placRankOneSphereBarToLiteralGradeColimit p) (barMark p) v) =
      FundamentalGroup.map (placRankOneSphereBarToLiteralOmegaRankOne p) (barMark p) v := by
  change placRankOneSphereBarToLiteralOmegaRankOne_piOneEquiv p (barMark p)
    ((gradeColimitPiOne p).symm (gradeColimitPiOne p v)) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- Under the marked comparison the forward native class from the actual
stabilized grade space has unit (q) in the literal May rank-one Q component. -/
theorem placLiteralGradeColimitPiOneToLiteralOmega_nativeUnits
    (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) {g : GK (rankOneFactors X rankOne)}
    (hg : IsPsiFrameLabel p q hpq g) :
    placLiteralMayRankOneOmegaPiOneUnits p (placRankOneSphereBarToLiteralOmegaRankOne p (barMark p))
      (placLiteralGradeColimitPiOneToLiteralOmega p
        (FundamentalGroup.map (placRankOneSphereBarToLiteralGradeColimit p) (barMark p)
          (FundamentalGroup.fromPath ⟦placNativeAdamsBarLoop p g⟧))) = primeLocalUnit p q hpq := by
  let x := barMark p
  let f := placRankOneSphereBarToLiteralOmegaRankOne p
  let i : C(rankOneSet p, literalOmega p) := ⟨Subtype.val, continuous_subtype_val⟩
  let v := FundamentalGroup.fromPath ⟦placNativeAdamsBarLoop p g⟧
  refine (congrArg (placLiteralMayRankOneOmegaPiOneUnits p (f x))
    (placLiteralGradeColimitPiOneToLiteralOmega_map p v)).trans ?_
  change placLiteralMayOmegaPiOneUnits p ((f x).val)
    (FundamentalGroup.map i (f x) (FundamentalGroup.map f x v)) = _
  exact (congrArg (placLiteralMayOmegaPiOneUnits p ((f x).val))
    (DFunLike.congr_fun (FundamentalGroup.map_comp i f x) v).symm).trans
    (placNativeAdamsBarLoop_toLiteralOmega_units p q hpq hg)

end StableAdams.PLocalStableAdamsConjecture
