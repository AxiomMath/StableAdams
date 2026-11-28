module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.SlotTensorDegree
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev X (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p

section Chart

variable (S : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj S).obj U)]

abbrev nativeTupleArity {q : ℕ} (s : (mayOperatorBar S) _⦋q⦌) := (ULift.down (mayOperatorBarFirstTag S s)).n

def nativeTupleRank {q : ℕ} (s : (mayOperatorBar S) _⦋q⦌) (i : Fin (nativeTupleArity S s)) : ℕ :=
  (mayOperatorBarGrade S s).1 i.succ

def nativeTupleTensor {q : ℕ} (s : (mayOperatorBar S) _⦋q⦌) (l : List (Fin (nativeTupleArity S s))) : CofSp :=
  tensorFam (C := CofSp) (mayOperatorBarTuple S (q := q) s).X l

theorem nativeTupleTensor_eq {q : ℕ} (s : (mayOperatorBar S) _⦋q⦌) (l : List (Fin (nativeTupleArity S s))) :
    nativeTupleTensor S s l = tensorFam (fun i ↦ powerSlotSpectrum S q (nativeTupleRank S s i)) l :=
  rfl

end Chart

private theorem picMk_eq_of_obj_eq (p : ℕ) {A B : CofSp} (hA : IsPicSpectrum p A)
    (hB : IsPicSpectrum p B) (e : A = B) :
    picMk p ⟨A, hA⟩ = picMk p ⟨B, hB⟩ := by
  cases e
  rfl

theorem nativeMayTupleTensor_isPic (p : ℕ) [Fact p.Prime] {q : ℕ}
    (s : (mayOperatorBar (X p)) _⦋q⦌) (l : List (Fin (nativeTupleArity (X p) s))) :
    IsPicSpectrum p (nativeTupleTensor (X p) s l) :=
  (nativeTupleTensor_eq (X p) s l).symm ▸ nativeSlotTensor_isPic p q (nativeTupleRank (X p) s) l

theorem nativeMayTupleTensor_degree (p : ℕ) [Fact p.Prime] {q : ℕ}
    (s : (mayOperatorBar (X p)) _⦋q⦌) (l : List (Fin (nativeTupleArity (X p) s)))
    (h : IsPicSpectrum p (nativeTupleTensor (X p) s l)) :
    picSetDegree p (picMk p ⟨nativeTupleTensor (X p) s l, h⟩) =
      2 * ((l.map (nativeTupleRank (X p) s)).sum : ℤ) := by
  let r := nativeTupleRank (X p) s
  have e := picMk_eq_of_obj_eq p h (nativeSlotTensor_isPic p q r l) (nativeTupleTensor_eq (X p) s l)
  exact (congrArg (picSetDegree p) e).trans (nativeSlotTensor_degree p q r l _)

end StableAdams.EvenPicardSpectrum.MayRectification
