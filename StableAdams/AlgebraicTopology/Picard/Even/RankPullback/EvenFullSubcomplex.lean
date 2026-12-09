module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.EvenRankTarget
public import StableAdams.AlgebraicTopology.SimplicialNerve.FullSubcategory
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Limits
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.SectionedFibrationClassification.BFGamma

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

private abbrev unary := FinPt.of 1
private abbrev unaryPicard := (evalU unary).obj (picardGamma p)
private abbrev unaryEven := (evalU unary).obj (strictEvenRankGamma p)
private abbrev degreeMap := (evalU unary).map (rankGamma p)
private abbrev projection := (evalU unary).map (strictEvenRankPicard p)
private abbrev halfRank := (evalU unary).map (strictEvenRankHalfRank p)
private abbrev doubled := (evalU unary).map doubleGamma
private abbrev picardAt (S : FinPt) := (evalU S).obj (picardGamma p)
private abbrev degreeAt (S : FinPt) := (evalU S).map (rankGamma p)
private abbrev projectAt (S : FinPt) := (evalU S).map (strictEvenRankPicard p)

private theorem tuplePullback (S : FinPt) :
    IsPullback (projectAt p S) ((evalU S).map (strictEvenRankHalfRank p))
      (degreeAt p S) ((evalU S).map doubleGamma) :=
  (IsPullback.of_hasPullback (rankGamma p) doubleGamma).map (evalU S)

private theorem projectEvenCoordinate (n : ℕ) (K : SimplexCategoryᵒᵖ)
    (x : ((evalU (FinPt.of n)).obj (strictEvenRankGamma p)).obj K) (i : Fin n) :
    IsEvenRank (Additive.toMul (((degreeAt p (FinPt.of n)).app K
      ((projectAt p (FinPt.of n)).app K x)).1 i.succ)) := by
  let S := FinPt.of n
  let w := ((evalU S).map (strictEvenRankHalfRank p)).app K x
  have square := ConcreteCategory.congr_hom
    (((tuplePullback p S).map (SSet.evaluation.obj K)).w) x
  change (degreeAt p S).app K ((projectAt p S).app K x) = ((evalU S).map doubleGamma).app K w
    at square
  have twice : (((evalU S).map doubleGamma).app K w).1 i.succ = _ :=
    doubleRankVec_succ n K w i
  rw [square, twice]
  let d := Multiplicative.toAdd (Additive.toMul (w.1 i.succ)).down
  change Even (d + d)
  exact ⟨d, rfl⟩

private theorem evenCoordinates_range (n : ℕ) (K : SimplexCategoryᵒᵖ)
    (x : (picardAt p (FinPt.of n)).obj K)
    (even : ∀ i : Fin n, IsEvenRank (Additive.toMul
      (((degreeAt p (FinPt.of n)).app (op ⦋0⦌) (CoherentNerveFullSubcategory.vtx x 0)).1 i.succ))) :
    ∃ w, (degreeAt p (FinPt.of n)).app K x = ((evalU (FinPt.of n)).map doubleGamma).app K w := by
  let r := degreeAt p (FinPt.of n)
  have nat := r.naturality_apply (SimplexCategory.const ⦋0⦌ K.unop
    (0 : Fin (K.unop.len + 1))).op x
  change r.app (op ⦋0⦌) (CoherentNerveFullSubcategory.vtx x 0) = r.app K x at nat
  have h : ∀ i : Fin n, IsEvenRank (Additive.toMul ((r.app K x).1 i.succ)) :=
    fun i => (congrArg (fun v : RankVec (FinPt.of n) => IsEvenRank (Additive.toMul (v.1 i.succ))) nat).mp
      (even i)
  obtain ⟨w, hw⟩ := doubleGamma_app_range (n := n) (K := K) (r.app K x) h
  exact ⟨w, hw.symm⟩

def picardEvenVertex (x : (unaryPicard p) _⦋0⦌) : Prop :=
  IsEvenRank (Additive.toMul (((degreeMap p).app (op ⦋0⦌) x).1 1))

def picardEvenFullSubcomplex : (unaryPicard p).Subcomplex :=
  CoherentNerveFullSubcategory.fullSub (picardEvenVertex p)

private theorem unaryPullback :
    IsPullback (projection p) (halfRank p) (degreeMap p) doubled :=
  tuplePullback p unary

private theorem projectionEven (x : (unaryEven p) _⦋0⦌) :
    picardEvenVertex p ((projection p).app (op ⦋0⦌) x) :=
  projectEvenCoordinate p 1 (op ⦋0⦌) x 0

private def projectToEvenFull :
    unaryEven p ⟶ (picardEvenFullSubcomplex p : SSet.{1}) :=
  CoherentNerveFullSubcategory.fullSub_lift (picardEvenVertex p) (projection p) (projectionEven p)

private theorem isIso_of_pullback_range {P X Y Z : SSet.{1}} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (pb : IsPullback a b f g)
    (V : X _⦋0⦌ → Prop) (ha : ∀ x, V (a.app _ x))
    (ginj : ∀ K, Function.Injective (g.app K))
    (range : ∀ K (x : X.obj K), x ∈ (CoherentNerveFullSubcategory.fullSub V).obj K →
      ∃ y, f.app K x = g.app K y) :
    IsIso (CoherentNerveFullSubcategory.fullSub_lift V a ha) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro K
  rw [isIso_iff_bijective]
  have square := pb.map (SSet.evaluation.obj K)
  constructor
  · intro x y equal
    have hxy : a.app K x = a.app K y := congrArg Subtype.val equal
    have coord (z : P.obj K) : f.app K (a.app K z) = g.app K (b.app K z) :=
      ConcreteCategory.congr_hom square.w z
    exact Types.ext_of_isPullback square hxy
      (ginj K ((coord x).symm.trans ((congrArg (f.app K) hxy).trans (coord y))))
  · rintro ⟨x, hx⟩
    obtain ⟨w, hw⟩ := range K x hx
    obtain ⟨z, hz, _⟩ := Types.exists_of_isPullback square x w hw
    exact ⟨z, Subtype.ext hz⟩

private theorem projectToEvenFull_isIso : IsIso (projectToEvenFull p) := by
  refine isIso_of_pullback_range (unaryPullback p) (picardEvenVertex p) (projectionEven p)
    (doubleGamma_app_injective unary) ?_
  intro K x hx
  apply evenCoordinates_range p 1 K x
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact hx (0 : Fin (K.unop.len + 1))

/-- The strict even-rank unary space is the full subcomplex of the actual
Picard unary space on components of even degree. -/
def strictEvenRankUnary_fullSubIso :
    unaryEven p ≅ (picardEvenFullSubcomplex p : SSet.{1}) :=
  @asIso _ _ _ _ (projectToEvenFull p) (projectToEvenFull_isIso p)

theorem strictEvenRankUnary_fullSubIso_projection :
    (strictEvenRankUnary_fullSubIso p).hom ≫ (picardEvenFullSubcomplex p).ι =
      (evalU unary).map (strictEvenRankPicard p) :=
  CoherentNerveFullSubcategory.fullSub_lift_ι (picardEvenVertex p) (projection p) (projectionEven p)

private abbrev evenDiagram := (strictEvenRankGamma p).obj ⋙ PtSSet.toSSet
private abbrev ambientDiagram := (picardGamma p).obj ⋙ PtSSet.toSSet

private abbrev evenProjectionNat : evenDiagram p ⟶ ambientDiagram p :=
  Functor.whiskerRight (strictEvenRankPicard p).hom PtSSet.toSSet

end StableAdams.EvenPicardSpectrum.MayRectification
