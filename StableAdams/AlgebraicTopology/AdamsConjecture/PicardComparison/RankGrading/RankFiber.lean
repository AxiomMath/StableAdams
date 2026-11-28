module

public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.HalfRankFiber
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseReplacement
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.ComponentRank
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RectifiedSpecial
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.RigidReedyU

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

private abbrev unary := evalU (FinPt.of 1)
private abbrev X := singularLocalTwoSphere p

abbrev originalMayUnary : SSet.{1} := unary.obj (sphereMayOperatorBarGamma p)

abbrev originalMayStrictEvenUnary : originalMayUnary p ⟶ strictEvenRankUnary p :=
  unary.map (originalMayStrictEvenLeg p)

private abbrev aug := unary.map (mayOperatorBarAugmentation (X p))
private abbrev literalRank := unary.map (mayZeroSectionGammaRankHom (X p))

private theorem discreteUnaryRank_map {Y : SSet.{1}} (rankMap : Y ⟶ unary.obj natU)
    {K L : SimplexCategoryᵒᵖ} (f : K ⟶ L) (x : Y.obj K) :
    ((rankMap.app L (Y.map f x)).val 1).down = ((rankMap.app K x).val 1).down :=
  congrArg (fun v : StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.Vec (ULift.{1} ℕ) (FinPt.of 1) => (v.val 1).down)
    (NatTrans.naturality_apply rankMap f x)

/-- The original May roof reads its unary natural rank through the actual augmentation. -/
def originalMayUnaryGrade (K : SimplexCategoryᵒᵖ)
    (x : (originalMayUnary p).obj K) : ℕ :=
  (((aug p ≫ literalRank p).app K x).val 1).down

theorem originalMayUnaryGrade_map {K L : SimplexCategoryᵒᵖ} (f : K ⟶ L)
    (x : (originalMayUnary p).obj K) :
    originalMayUnaryGrade p L ((originalMayUnary p).map f x) = originalMayUnaryGrade p K x := by
  unfold originalMayUnaryGrade
  exact discreteUnaryRank_map (Y := originalMayUnary p) (aug p ≫ literalRank p) f x

private theorem originalMayStrictEvenUnary_grade_vertex (x : (originalMayUnary p) _⦋0⦌) :
    strictEvenRankUnaryGrade p (op ⦋0⦌) ((originalMayStrictEvenUnary p).app _ x) =
      ULift.up (Int.ofNat (originalMayUnaryGrade p (op ⦋0⦌) x)) := by
  have h := sphereMayOperatorBarHalfRank_component_triangle p (sphereMayOperatorBarGamma_isSpecial p)
    (SSet.π₀.mk x)
  let rank := unary.map (sphereMayOperatorBarHalfRank p (originalMayStrictLaws p))
  let v : RankVec (FinPt.of 1) := rank.app (op ⦋0⦌) x
  change Multiplicative.toAdd
      (GrouplikeOmegaSpectrum.hmEval RankGroup (SSet.π₀.mk (GrouplikeOmegaSpectrum.ofV RankGroup v))).down =
    Int.ofNat (mayZeroSectionGammaComponentRank (X p) (SSet.π₀.mk ((aug p).app (op ⦋0⦌) x))) at h
  rw [hmEval_rankVec] at h
  have projection := congrArg (fun (m : sphereMayOperatorBarGamma p ⟶ rankGammaTarget) =>
    (unary.map m).app (op ⦋0⦌) x) (originalMayStrictEvenLeg_halfRank p)
  apply ULift.ext
  change Multiplicative.toAdd
      (Additive.toMul ((((unary.map (originalMayStrictEvenLeg p ≫ strictEvenRankHalfRank p)).app
        (op ⦋0⦌)) x).val 1)).down = _
  rw [projection]
  exact h

/-- The actual strict even May leg preserves the unary grade, with the natural
rank included as an integral half-rank. -/
theorem originalMayStrictEvenUnary_grade (K : SimplexCategoryᵒᵖ)
    (x : (originalMayUnary p).obj K) :
    strictEvenRankUnaryGrade p K ((originalMayStrictEvenUnary p).app K x) =
      ULift.up (Int.ofNat (originalMayUnaryGrade p K x)) := by
  let vertexFace : K ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ K.unop 0).op
  have natural := NatTrans.naturality_apply (originalMayStrictEvenUnary p) vertexFace x
  have h := originalMayStrictEvenUnary_grade_vertex p ((originalMayUnary p).map vertexFace x)
  rw [natural, strictEvenRankUnaryGrade_map, originalMayUnaryGrade_map] at h
  exact h

/-- The simplicial subset of the original May roof at a fixed natural rank. -/
def originalMayUnaryFiber (k : ℕ) : SSet.{1} where
  obj K := { x : (originalMayUnary p).obj K // originalMayUnaryGrade p K x = k }
  map f := TypeCat.ofHom fun x => Subtype.mk ((originalMayUnary p).map f x.val)
    ((originalMayUnaryGrade_map p f x.val).trans x.property)
  map_id K := by
    ext x
    exact ConcreteCategory.congr_hom ((originalMayUnary p).map_id K) x.val
  map_comp f g := by
    ext x
    exact ConcreteCategory.congr_hom ((originalMayUnary p).map_comp f g) x.val

def originalMayUnaryFiberInclusion (k : ℕ) : originalMayUnaryFiber p k ⟶ originalMayUnary p where
  app _ := TypeCat.ofHom Subtype.val

/-- The actual May map on one fibre, with the integral half-rank fixed by its
source grade. -/
def originalMayStrictEvenUnaryFiberMap (k : ℕ) :
    originalMayUnaryFiber p k ⟶ strictEvenRankUnaryFiber p (ULift.up (Int.ofNat k)) where
  app K := TypeCat.ofHom fun x => Subtype.mk ((originalMayStrictEvenUnary p).app K x.val)
    ((originalMayStrictEvenUnary_grade p K x.val).trans (congrArg (ULift.up ∘ Int.ofNat) x.property))
  naturality _ _ f := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    exact NatTrans.naturality_apply (originalMayStrictEvenUnary p) f x.val

@[reassoc]
theorem originalMayStrictEvenUnaryFiberMap_inclusion (k : ℕ) :
    originalMayStrictEvenUnaryFiberMap p k ≫ strictEvenRankUnaryFiberInclusion p
      (ULift.up (Int.ofNat k)) =
    originalMayUnaryFiberInclusion p k ≫ originalMayStrictEvenUnary p := rfl

end StableAdams.EvenPicardSpectrum.MayRectification
