module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.SimplexGrading
public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.HalfRankFiber
public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.Special
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.McDuffSegalGroupCompletion

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

private abbrev B := strictEvenRankGamma p
private abbrev X := strictEvenRankUnary p
private abbrev Binary := PtSSet.toSSet.obj ((B p).obj.obj (FinPt.of 2))
private abbrev Pair := SSetPow (X p) 2
private abbrev Degree := ULift.{1} ℤ
private abbrev PairDegree := Degree × Degree

private def unaryGrading : SimplexGrading (X p) Degree where
  degree := strictEvenRankUnaryGrade p
  degree_map := strictEvenRankUnaryGrade_map p

private def pairGrading : SimplexGrading (Pair p) PairDegree where
  degree K x := (strictEvenRankUnaryGrade p K (x 0), strictEvenRankUnaryGrade p K (x 1))
  degree_map f x := Prod.ext (strictEvenRankUnaryGrade_map p f (x 0))
    (strictEvenRankUnaryGrade_map p f (x 1))

private def binaryGrading : SimplexGrading (Binary p) PairDegree where
  degree K x := (pairGrading p).degree K (((B p).segalMap 2).app K x)
  degree_map f x := by
    dsimp only
    rw [NatTrans.naturality_apply]
    exact (pairGrading p).degree_map f _

private def decode (a : Additive RankGroup) : Degree :=
  ⟨Multiplicative.toAdd (Additive.toMul a).down⟩

private theorem fold_grade (K : SimplexCategoryᵒᵖ) (x : (Binary p).obj K) :
    (unaryGrading p).degree K ((foldB (B p)).app K x) =
      ((binaryGrading p).degree K x).2 + ((binaryGrading p).degree K x).1 := by
  let r := strictEvenRankHalfRank p
  let a : MonoidGamma.Vec (Additive RankGroup) (FinPt.of 2) :=
    ((evalU (FinPt.of 2)).map r).app K x
  have hfold : strictEvenRankUnaryGrade p K ((foldB (B p)).app K x) =
      decode ((MonoidGamma.push (FinPt.fold 2) a).val 1) := by
    exact congrArg (fun v : MonoidGamma.Vec (Additive RankGroup) (FinPt.of 1) =>
      decode (v.val 1)) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (foldB_natural r) K) x)
  have hproj (i : Fin 2) :
      strictEvenRankUnaryGrade p K (((B p).segalMap 2).app K x i) =
        decode (a.val i.succ) := by
    have hs := ConcreteCategory.congr_hom
      (NatTrans.congr_app (GammaSpace.segalMap_naturality r.hom 2) K) x
    exact (congrArg (fun v : (Fin 2) → MonoidGamma.Vec (Additive RankGroup) (FinPt.of 1) =>
      decode ((v i).val 1)) hs).trans
      (congrArg decode (MonoidGamma.push_proj_one (Additive RankGroup) 2 i a))
  change strictEvenRankUnaryGrade p K ((foldB (B p)).app K x) =
    strictEvenRankUnaryGrade p K (((B p).segalMap 2).app K x 1) +
      strictEvenRankUnaryGrade p K (((B p).segalMap 2).app K x 0)
  rw [hfold, hproj, hproj, MonoidGamma.push_fold_two, add_comm]
  rfl

private theorem inclV_grade (v : (X p) _⦋0⦌)
    (hv : strictEvenRankUnaryGrade p (op ⦋0⦌) v = 1)
    (K : SimplexCategoryᵒᵖ) (x : (X p).obj K) :
    (pairGrading p).degree K ((inclV (X p) v).app K x) =
      (1, (unaryGrading p).degree K x) :=
  Prod.ext ((strictEvenRankUnaryGrade_map p (SimplexCategory.const K.unop ⦋0⦌ 0).op v).trans hv) rfl

variable (v : (X p) _⦋0⦌) (hv : strictEvenRankUnaryGrade p (op ⦋0⦌) v = 1)
  (k : Degree) (n : ℕ)

/-- The ordered pairs in the target unary space of half-ranks one and `k`. -/
abbrev strictEvenRankTranslationPair (k : ULift.{1} ℤ) := (pairGrading p).fibre (1, k)

/-- The binary target simplices with Segal projections of half-ranks one and `k`. -/
abbrev strictEvenRankTranslationBinary (k : ULift.{1} ℤ) := (binaryGrading p).fibre (1, k)

/-- Insert the chosen rank-one translating vertex into the first coordinate. -/
def strictEvenRankTranslationInsert :
    strictEvenRankUnaryFiber p k ⟶ strictEvenRankTranslationPair p k :=
  SimplexGrading.fibreMap (unaryGrading p) (pairGrading p)
    (inclV (X p) v) (fun i => (1, i)) (inclV_grade p v hv) k

/-- Restrict the literal binary Segal map to the indicated bidegree. -/
def strictEvenRankTranslationSegal :
    strictEvenRankTranslationBinary p k ⟶ strictEvenRankTranslationPair p k :=
  SimplexGrading.fibreMap (binaryGrading p) (pairGrading p)
    ((B p).segalMap 2) id (fun _ _ => rfl) (1, k)

/-- Restrict the literal Γ-fold to its successor fibre. -/
def strictEvenRankTranslationFold :
    strictEvenRankTranslationBinary p k ⟶ strictEvenRankUnaryFiber p (k + 1) :=
  SimplexGrading.fibreMap (binaryGrading p) (unaryGrading p)
    (foldB (B p)) (fun i => i.2 + i.1) (fold_grade p) (1, k)

/-- The reversed leg of the translation zigzag is a weak equivalence. -/
theorem strictEvenRankTranslationSegal_weak :
    SSetW.IsWeakEquivalence (strictEvenRankTranslationSegal p k) :=
  SimplexGrading.fibreMap_weak (binaryGrading p) (pairGrading p) ((B p).segalMap 2)
    (fun _ _ => rfl) (strictEvenRankGamma_isSpecial p 2) (1, k)

local notation "inc" => strictEvenRankTranslationInsert p v hv k
local notation "seg" => strictEvenRankTranslationSegal p k
local notation "fold" => strictEvenRankTranslationFold p k
local notation "H" "(" f ")" => SSet.homologyMap f liftedIntegerCoefficient n

private theorem seg_isIso : IsIso (H (seg)) :=
  isIso_homologyMap_of_weak (ULift.{1} ℤ) _ (strictEvenRankTranslationSegal_weak p k) n

/-- The homology map obtained by inserting rank one, inverting the
restricted Segal isomorphism, and folding into the successor fibre. -/
def strictEvenRankTranslation :
    SSet.homology (strictEvenRankUnaryFiber p k) liftedIntegerCoefficient n ⟶
      SSet.homology (strictEvenRankUnaryFiber p (k + 1)) liftedIntegerCoefficient n :=
  letI := seg_isIso p k n
  H (inc) ≫ inv (H (seg)) ≫ H (fold)

/-- The homology of the geometric translation zigzag is the existing target translation. -/
theorem strictEvenRankTranslation_eq_zigzag
    [IsIso (H (seg))] :
    strictEvenRankTranslation p v hv k n = H (inc) ≫ inv (H (seg)) ≫ H (fold) := rfl

/-- The actual fold translation carries the homology of each half-rank
fibre into that of its successor through these fibre inclusions. -/
theorem strictEvenRankTranslation_square :
    H (strictEvenRankUnaryFiberInclusion p k) ≫
      actH (ULift.{1} ℤ) (B p) (strictEvenRankGamma_isSpecial p) v n =
    strictEvenRankTranslation p v hv k n ≫ H (strictEvenRankUnaryFiberInclusion p (k + 1)) := by
  let := seg_isIso p k n
  have := isIso_homologyMap_of_weak (ULift.{1} ℤ) ((B p).segalMap 2)
    (strictEvenRankGamma_isSpecial p 2) n
  have hs : H ((binaryGrading p).inclusion (1, k)) ≫ H ((B p).segalMap 2) =
      H (seg) ≫ H ((pairGrading p).inclusion (1, k)) := by
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp]
    rfl
  have hinv : H ((pairGrading p).inclusion (1, k)) ≫ inv (H ((B p).segalMap 2)) =
      inv (H (seg)) ≫ H ((binaryGrading p).inclusion (1, k)) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← hs, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hi : H (strictEvenRankUnaryFiberInclusion p k) ≫ H (inclV (X p) v) =
      H (inc) ≫ H ((pairGrading p).inclusion (1, k)) := by
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp]
    rfl
  have hf : H ((binaryGrading p).inclusion (1, k)) ≫ H (foldB (B p)) =
      H (fold) ≫ H (strictEvenRankUnaryFiberInclusion p (k + 1)) := by
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp]
    rfl
  change H (strictEvenRankUnaryFiberInclusion p k) ≫
      H (inclV (X p) v) ≫ inv (H ((B p).segalMap 2)) ≫ H (foldB (B p)) =
    (H (inc) ≫ inv (H (seg)) ≫ H (fold)) ≫ H (strictEvenRankUnaryFiberInclusion p (k + 1))
  calc
    _ = (H (strictEvenRankUnaryFiberInclusion p k) ≫ H (inclV (X p) v)) ≫
        inv (H ((B p).segalMap 2)) ≫ H (foldB (B p)) := (Category.assoc _ _ _).symm
    _ = (H (inc) ≫ H ((pairGrading p).inclusion (1, k))) ≫
        inv (H ((B p).segalMap 2)) ≫ H (foldB (B p)) :=
      congrArg (fun f => f ≫ inv (H ((B p).segalMap 2)) ≫ H (foldB (B p))) hi
    _ = H (inc) ≫ (H ((pairGrading p).inclusion (1, k)) ≫
        inv (H ((B p).segalMap 2))) ≫ H (foldB (B p)) := by simp only [Category.assoc]
    _ = H (inc) ≫ (inv (H (seg)) ≫ H ((binaryGrading p).inclusion (1, k))) ≫
        H (foldB (B p)) := congrArg (fun f => H (inc) ≫ f ≫ H (foldB (B p))) hinv
    _ = H (inc) ≫ inv (H (seg)) ≫
        (H ((binaryGrading p).inclusion (1, k)) ≫ H (foldB (B p))) := by simp only [Category.assoc]
    _ = H (inc) ≫ inv (H (seg)) ≫
        (H (fold) ≫ H (strictEvenRankUnaryFiberInclusion p (k + 1))) :=
      congrArg (fun f => H (inc) ≫ inv (H (seg)) ≫ f) hf
    _ = _ := by simp only [Category.assoc]

end StableAdams.EvenPicardSpectrum.MayRectification
