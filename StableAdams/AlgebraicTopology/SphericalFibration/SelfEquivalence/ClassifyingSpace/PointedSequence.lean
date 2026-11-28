module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.MonoidBar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1})
private abbrev cat (k : ℕ) := (selfEqRankMonoidAction X k).actionCat
private abbrev vertex (k : ℕ) := (cat X k).singBase PUnit.unit (op ⦋0⦌)

/-- The single object gives the distinguished vertex of the rank-k monoid bar. -/
def selfEqRankMonoidPointed (k : ℕ) : PtSSet.{1} := ofSSet (cat X k).singNerve (vertex X k)

private theorem vertex_unique (k : ℕ) (x y : (cat X k).singNerve _⦋0⦌) : x = y := by
  apply (TopCat.toSSetObjEquiv ((cat X k).internalNerve.obj (op ⦋0⦌)) (op ⦋0⦌)).injective
  refine ContinuousMap.ext fun w => ComposableArrows.ext₀ ?_
  exact (Subsingleton.elim _ _ : (_ : PUnit.{2}) = _)

/-- Regard a vertex-preserving simplicial map as a map of pointed simplicial sets. -/
def pointedAtMap {A B : SSet.{1}} (f : A ⟶ B) (a : A _⦋0⦌) (b : B _⦋0⦌)
    (h : f.app _ a = b) : ofSSet A a ⟶ ofSSet B b := by
  refine liftHom ((ofSSetIso A a).hom ≫ f ≫ (ofSSetIso B b).inv) ?_
  intro n
  exact (NatTrans.naturality_apply f (toZero n) a).trans (congrArg (B.map (toZero n)) h)

/-- Successor map preserving the actual mark at every simplex degree. -/
def selfEqRankMonoidPointedStep (k : ℕ) : selfEqRankMonoidPointed X k ⟶ selfEqRankMonoidPointed X (k+1) :=
  pointedAtMap (selfEqRankMonoidBarTensor X k).singNerveMap (vertex X k) (vertex X (k+1))
    (vertex_unique X (k+1) _ _)

def selfEqRankMonoidPointedSeq : ℕ ⥤ PtSSet.{1} :=
  Functor.ofSequence (X := selfEqRankMonoidPointed X) (selfEqRankMonoidPointedStep X)

theorem selfEqRankMonoidPointedSeq_connected (k : ℕ) :
    PathConnectedSpace (OmegaSpectrumReplacement.rp ((selfEqRankMonoidPointedSeq X).obj k)).X := by
  let K := PtSSet.toSSet.obj ((selfEqRankMonoidPointedSeq X).obj k)
  have : Subsingleton K.π₀ := ⟨fun x y => by
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective x
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective y
    exact congrArg SSet.π₀.mk (vertex_unique X k a b)⟩
  exact pathConnectedSpace_iff_zerothHomotopy.2
    ⟨⟨ZerothHomotopy.mk (OmegaSpectrumReplacement.rp ((selfEqRankMonoidPointedSeq X).obj k)).pt⟩,
      (piZeroRealizationEquiv K).injective.subsingleton⟩

end StableAdams.EvenPicardSpectrum
