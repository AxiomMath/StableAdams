module

public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.HomologyTranslation
import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.HomologyTranslationIso
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.McDuffSegalGroupCompletion

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (v : (strictEvenRankUnary p) _⦋0⦌)
  (hv : strictEvenRankUnaryGrade p _ v = 1) (q : ℕ)

abbrev strictEvenRankNonnegativeHomology (k : ℕ) :=
  SSet.homology (strictEvenRankUnaryFiber p (ULift.up (k : ℤ))) liftedIntegerCoefficient q

/-- The nonnegative half-rank fibres with the actual target fold translation on homology. -/
def strictEvenRankTranslationSeq : ℕ ⥤ ModuleCat.{1} (ULift.{1} ℤ) :=
  Functor.ofSequence (X := strictEvenRankNonnegativeHomology p q) (fun k => strictEvenRankTranslation p v hv (ULift.up (k : ℤ)) q)

private def fromZero (p : ℕ) [Fact p.Prime] (v : (strictEvenRankUnary p) _⦋0⦌)
    (hv : strictEvenRankUnaryGrade p _ v = 1) (q : ℕ) : (k : ℕ) → (strictEvenRankNonnegativeHomology p q 0 ≅ strictEvenRankNonnegativeHomology p q k) :=
  Nat.rec (motive := fun k => strictEvenRankNonnegativeHomology p q 0 ≅ strictEvenRankNonnegativeHomology p q k) (Iso.refl _) fun k ih =>
    letI := strictEvenRankTranslation_isIso p v hv (ULift.up (k : ℤ)) q
    ih ≪≫ asIso (strictEvenRankTranslation p v hv (ULift.up (k : ℤ)) q)

/-- Iterating the fold identifies the nonnegative target diagram with its zero fibre. -/
def strictEvenRankTranslationSeq_zeroIso :
    (Functor.const ℕ).obj (strictEvenRankNonnegativeHomology p q 0) ≅ strictEvenRankTranslationSeq p v hv q := by
  let f : (Functor.const ℕ).obj (strictEvenRankNonnegativeHomology p q 0) ⟶ strictEvenRankTranslationSeq p v hv q :=
    NatTrans.ofSequence (fun k => (fromZero p v hv q k).hom) fun k => by
      simp only [Functor.const_obj_map, strictEvenRankTranslationSeq,
        Functor.ofSequence_map_homOfLE_succ]
      rfl
  have h : ∀ k, IsIso (f.app k) := fun k => (fromZero p v hv q k).isIso_hom
  exact @asIso _ _ _ _ f (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ f h)

end StableAdams.EvenPicardSpectrum.MayRectification
