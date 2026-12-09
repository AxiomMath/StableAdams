module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.IntegralRank
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.ZeroSpaceComponents
import StableAdams.AlgebraicTopology.GammaSpace.Graded.StableRank

@[expose] public section

/-!
# Signed rank on literal May Q and the actual rank-one sphere-bar arrow
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.EvenPicardSpectrum
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalIntegerRank
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

set_option autoImplicit false

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private unary fibreInclusion from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
open private qZeroSSet unaryToQ sphereBar sphereBarInclusion from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option quotPrecheck false

variable (p : ℕ) [Fact p.Prime]

local notation "X" => singularLocalTwoSphere p
local notation "T" => mayZeroSectionGamma X
local notation "tgt" => (mayRigSObjK (selfEqFixedSmash X)).X.zeroGraded
local notation "r₁" => RankOneFractureZero.rankOne

/-- The actual path components of literal May Q are indexed by signed complex rank. -/
def placLiteralMayOmegaComponentRank : ZerothHomotopy (SSet.toTop.obj (qZeroSSet T)) ≃ ℤ :=
  (piZeroRealizationEquiv (qZeroSSet T)).trans
    ((placDerivedZeroComponentEquiv (T).nabla).trans (mayZeroSectionSpectrumIntegralRankEquiv X).toEquiv)

/-- Every point of the actual unary May grade enters Q with rank one. -/
theorem placMayRankOneGradeToLiteralOmega_rank
    (x : SSet.toTop.obj (GradedGamma.fiber tgt 1 r₁)) :
    placLiteralMayOmegaComponentRank p
      (ZerothHomotopy.mk ((SSet.toTop.map (placMayRankOneGradeToLiteralOmegaSimplicial p)).hom x)) =
      1 := by
  let S := GradedGamma.fiber tgt 1 r₁
  let F := placMayRankOneGradeToLiteralOmegaSimplicial p
  let c := ZerothHomotopy.mk x
  change mayZeroSectionSpectrumIntegralRankEquiv X (placDerivedZeroComponentEquiv (T).nabla
    (piZeroRealizationEquiv (qZeroSSet T) (zerothMap (SSet.toTop.map F).hom c))) = 1
  rw [piZeroRealizationEquiv_naturality]
  change mayZeroSectionSpectrumIntegralRankEquiv X (placDerivedZeroComponentEquiv (T).nabla
    (SSet.mapπ₀ (fibreInclusion tgt r₁ ≫ unaryToQ T) (piZeroRealizationEquiv S c))) = 1
  rw [SSet.mapπ₀_comp_apply]
  let d := piZeroRealizationEquiv S c
  change mayZeroSectionSpectrumIntegralRankEquiv X (placSegalComponent T
    (SSet.mapπ₀ (fibreInclusion tgt r₁) d)) = 1
  rw [placSegalComponent_eq_stableHom T (mayZeroSectionGamma_isSpecial X)]
  let a : ((tgt).E.level 1).π₀ := SSet.mapπ₀ (fibreInclusion tgt r₁) d
  refine (gradingRank_component tgt (mayZeroSectionGamma_isSpecial X) a).trans ?_
  obtain ⟨v, hv⟩ := SSet.π₀.mk_surjective d
  have ha : a = SSet.π₀.mk ((fibreInclusion tgt r₁).app _ v) :=
    (congrArg (SSet.mapπ₀ (fibreInclusion tgt r₁)) hv).symm.trans (SSet.mapπ₀_mk _ v)
  apply (congrArg (fun b => (componentRank tgt b : ℤ)) ha).trans
  change ((tgt).grade 1 (op ⦋0⦌) v.1).1 1 = (1 : ℤ)
  rw [v.2]
  rfl

private theorem sphereBar_toGrade :
    placRankOneSphereBarToLiteralOmegaSimplicial p =
      ((mayZeroSectionGammaRankMonoidBarIso X 1).hom ≫ (placMayRankOneZeroGradeIso p).inv) ≫
        placMayRankOneGradeToLiteralOmegaSimplicial p := by
  let e := placMayRankOneZeroGradeIso p
  have h : e.inv ≫ fibreInclusion tgt r₁ = mayZeroSectionGammaGradeInclusion X (unaryNatGrade 1) := by
    rw [← placMayRankOneZeroGradeIso_inclusion p]
    exact e.inv_hom_id_assoc _
  change ((mayZeroSectionGammaRankMonoidBarIso X 1).hom ≫ mayZeroSectionGammaGradeInclusion X (unaryNatGrade 1)) ≫
      unaryToQ T = ((mayZeroSectionGammaRankMonoidBarIso X 1).hom ≫ e.inv) ≫ fibreInclusion tgt r₁ ≫ unaryToQ T
  rw [Category.assoc, Category.assoc, ← Category.assoc e.inv, h]

/-- The whole literal one-object sphere-bar lower arrow lies in Q rank one. -/
theorem placRankOneSphereBarToLiteralOmega_rank (x : SSet.toTop.obj (sphereBar p)) :
    placLiteralMayOmegaComponentRank p
      (ZerothHomotopy.mk ((SSet.toTop.map (placRankOneSphereBarToLiteralOmegaSimplicial p)).hom x)) =
      1 := by
  rw [sphereBar_toGrade, Functor.map_comp]
  exact placMayRankOneGradeToLiteralOmega_rank p (SSet.toTop.map _ x)

/-- The same actual lower arrow with codomain restricted to the rank-one component. -/
def placRankOneSphereBarToLiteralOmegaRankOne :
    C(SSet.toTop.obj (sphereBar p),
      {x : SSet.toTop.obj (qZeroSSet T) //
        placLiteralMayOmegaComponentRank p (ZerothHomotopy.mk x) = 1}) := by
  let F := (SSet.toTop.map (placRankOneSphereBarToLiteralOmegaSimplicial p)).hom
  let h := placRankOneSphereBarToLiteralOmega_rank p
  exact ⟨fun x => ⟨F x, h x⟩, F.continuous.subtype_mk h⟩

end StableAdams.PLocalStableAdamsConjecture
