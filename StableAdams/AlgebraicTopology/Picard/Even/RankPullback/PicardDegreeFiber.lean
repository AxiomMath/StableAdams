module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankFiber
import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.EvenFullSubcomplex
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial TypeCat StableAdams.GammaSpaceHomotopyTheory
open StableAdams.SectionedFibrationClassification.BFGamma

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

private abbrev unary := FinPt.of 1
private abbrev picardUnary := (evalU unary).obj (picardGamma p)
private abbrev project := (evalU unary).map (strictEvenRankPicard p)
private abbrev rank := (evalU unary).map (rankGamma p)
private abbrev unaryRanks := (Functor.const SimplexCategoryᵒᵖ).obj (RankVec unary)

private def readDegree (v : RankVec unary) : ℤ :=
  Multiplicative.toAdd (Additive.toMul (v.1 1)).down

private theorem readDegree_map {X : SSet.{1}} (rankMap : X ⟶ unaryRanks)
    {K L : SimplexCategoryᵒᵖ} (f : K ⟶ L) (x : X.obj K) :
    readDegree (rankMap.app L (X.map f x)) = readDegree (rankMap.app K x) :=
  congrArg readDegree (rankMap.naturality_apply f x)

def ambientPicardUnaryDegree (K : SimplexCategoryᵒᵖ) (x : (picardUnary p).obj K) : ℤ :=
  readDegree ((rank p).app K x)

theorem ambientPicardUnaryDegree_map {K L : SimplexCategoryᵒᵖ}
    (f : K ⟶ L) (x : (picardUnary p).obj K) :
    ambientPicardUnaryDegree p L ((picardUnary p).map f x) = ambientPicardUnaryDegree p K x :=
  readDegree_map (rank p) f x

def ambientPicardUnaryDegreeFiber (d : ℤ) : SSet.{1} where
  obj K := {x : (picardUnary p).obj K // ambientPicardUnaryDegree p K x = d}
  map f := ↾fun x => ⟨(picardUnary p).map f x.val,
    (ambientPicardUnaryDegree_map p f x.val).trans x.property⟩
  map_id K := by
    ext x
    exact ConcreteCategory.congr_hom ((picardUnary p).map_id K) x.val
  map_comp f g := by
    ext x
    exact ConcreteCategory.congr_hom ((picardUnary p).map_comp f g) x.val

def ambientPicardUnaryDegreeFiberInclusion (d : ℤ) :
    ambientPicardUnaryDegreeFiber p d ⟶ picardUnary p where
  app _ := ↾Subtype.val

private theorem readDegree_double (K : SimplexCategoryᵒᵖ) (w : RankVec unary) :
    readDegree (((doubleGamma.hom.app unary).app K).toFun w) = 2 * readDegree w := by
  have val : (((doubleGamma.hom.app unary).app K).toFun w).1 (0 : Fin 1).succ =
      Additive.ofMul (doubleDegree (Additive.toMul (w.1 (0 : Fin 1).succ))) :=
    doubleRankVec_succ 1 K w 0
  unfold readDegree
  change Multiplicative.toAdd (Additive.toMul
    ((((doubleGamma.hom.app unary).app K).toFun w).1 (0 : Fin 1).succ)).down = _
  rw [val]
  let d := readDegree w
  change d + d = 2 * d
  exact (two_mul d).symm

theorem strictEvenRankUnaryProjection_degree (K : SimplexCategoryᵒᵖ)
    (x : (strictEvenRankUnary p).obj K) :
    ambientPicardUnaryDegree p K ((project p).app K x) = 2 * (strictEvenRankUnaryGrade p K x).down := by
  let w := ((evalU unary).map (strictEvenRankHalfRank p)).app K x
  let evaluate := evalU unary
  let doubled := evaluate.map doubleGamma
  let half := evaluate.map (strictEvenRankHalfRank p)
  have baseSquare : strictEvenRankPicard p ≫ rankGamma p =
      strictEvenRankHalfRank p ≫ doubleGamma := pullback.condition
  have square : project p ≫ rank p = half ≫ doubled :=
    (evaluate.map_comp (strictEvenRankPicard p) (rankGamma p)).symm.trans
      ((congrArg evaluate.map baseSquare).trans (evaluate.map_comp (strictEvenRankHalfRank p) doubleGamma))
  have agree : (rank p).app K ((project p).app K x) = doubled.app K w :=
    congrArg (fun m : strictEvenRankUnary p ⟶ unaryRanks => m.app K x) square
  exact (congrArg readDegree agree).trans (readDegree_double K w)

private def toAmbientDegreeFiber (k : ULift.{1} ℤ) :
    strictEvenRankUnaryFiber p k ⟶ ambientPicardUnaryDegreeFiber p (2 * k.down) where
  app K := ↾fun x => ⟨(project p).app K x.val,
    (strictEvenRankUnaryProjection_degree p K x.val).trans
      (congrArg (fun d : ULift.{1} ℤ => 2 * d.down) x.property)⟩
  naturality K L f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact (project p).naturality_apply f x.val

private theorem toAmbientDegreeFiber_isIso (k : ULift.{1} ℤ) :
    IsIso (toAmbientDegreeFiber p k) := by
  let e := strictEvenRankUnary_fullSubIso p
  have project_eq : e.hom ≫ (picardEvenFullSubcomplex p).ι = project p :=
    strictEvenRankUnary_fullSubIso_projection p
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro K
  have he : Function.Bijective (e.hom.app K) := (isIso_iff_bijective _).1 inferInstance
  have app_eq (x : (strictEvenRankUnary p).obj K) :
      (e.hom.app K x).val = (project p).app K x :=
    congrArg (fun m : strictEvenRankUnary p ⟶ picardUnary p => m.app K x) project_eq
  rw [isIso_iff_bijective]
  constructor
  · intro x y h
    apply Subtype.ext
    apply he.1
    apply Subtype.ext
    exact (app_eq x.val).trans ((congrArg Subtype.val h).trans (app_eq y.val).symm)
  · rintro ⟨y, hy⟩
    have even : y ∈ (picardEvenFullSubcomplex p).obj K := by
      intro i
      change Even (ambientPicardUnaryDegree p (op ⦋0⦌) (CoherentNerveFullSubcategory.vtx y i))
      rw [ambientPicardUnaryDegree_map p, hy]
      exact ⟨k.down, two_mul _⟩
    obtain ⟨x, hx⟩ := he.2 ⟨y, even⟩
    have image : (project p).app K x = y :=
      (app_eq x).symm.trans (congrArg Subtype.val hx)
    have twice := strictEvenRankUnaryProjection_degree p K x
    rw [image, hy] at twice
    have kx : strictEvenRankUnaryGrade p K x = k := by
      apply ULift.ext
      omega
    exact ⟨⟨x, kx⟩, Subtype.ext image⟩

/-- Over the actual Picard unary space, integral half-rank `k` is the
ambient degree-`2k` fibre. -/
def strictEvenRankUnaryFiber_ambientIso (k : ULift.{1} ℤ) :
    strictEvenRankUnaryFiber p k ≅ ambientPicardUnaryDegreeFiber p (2 * k.down) :=
  @asIso _ _ _ _ (toAmbientDegreeFiber p k) (toAmbientDegreeFiber_isIso p k)

@[reassoc]
theorem strictEvenRankUnaryFiber_ambientIso_inclusion (k : ULift.{1} ℤ) :
    (strictEvenRankUnaryFiber_ambientIso p k).hom ≫
      ambientPicardUnaryDegreeFiberInclusion p (2 * k.down) =
    strictEvenRankUnaryFiberInclusion p k ≫ project p := rfl

def originalMayAmbientDegreeFiberMap (k : ℕ) :
    originalMayUnaryFiber p k ⟶ ambientPicardUnaryDegreeFiber p (2 * (k : ℤ)) :=
  originalMayStrictEvenUnaryFiberMap p k ≫
    (strictEvenRankUnaryFiber_ambientIso p (ULift.up (Int.ofNat k))).hom

theorem originalMayAmbientDegreeFiberMap_inclusion (k : ℕ) :
    originalMayAmbientDegreeFiberMap p k ≫ ambientPicardUnaryDegreeFiberInclusion p (2 * (k : ℤ)) =
      originalMayUnaryFiberInclusion p k ≫
        (evalU unary).map (sphereMayOperatorBarToPicard p (originalMayStrictLaws p)) := by
  have projected : originalMayStrictEvenUnary p ≫ project p =
      (evalU unary).map (sphereMayOperatorBarToPicard p (originalMayStrictLaws p)) :=
    ((evalU unary).map_comp (originalMayStrictEvenLeg p) (strictEvenRankPicard p)).symm.trans
      (congrArg (evalU unary).map (originalMayStrictEvenLeg_picard p))
  let grade : ULift.{1} ℤ := ULift.up (Int.ofNat k)
  let f := originalMayStrictEvenUnaryFiberMap p k
  let e := (strictEvenRankUnaryFiber_ambientIso p grade).hom
  let i := ambientPicardUnaryDegreeFiberInclusion p (2 * grade.down)
  exact (Category.assoc f e i).trans
    ((congrArg (f ≫ ·) (strictEvenRankUnaryFiber_ambientIso_inclusion p grade)).trans
      ((originalMayStrictEvenUnaryFiberMap_inclusion_assoc p k (project p)).trans
        (congrArg (originalMayUnaryFiberInclusion p k ≫ ·) projected)))

end StableAdams.EvenPicardSpectrum.MayRectification
