module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.SequentialLocalization
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.IntegerCoefficients
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory
open scoped Simplicial

namespace StableAdams.McDuffSegalGroupCompletion

theorem integerRestriction_pow_apply {M : ModuleCat.{1} (ULift.{1} ℤ)}
    (a : M ⟶ M) (k : ℕ) (x : M) :
    ((integerRestriction.map a).hom ^ k) x = (a.hom ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ, Module.End.mul_apply]
    exact ih (a.hom x)

theorem seqData_integerRestriction_iff {M N : ModuleCat.{1} (ULift.{1} ℤ)}
    (a : M ⟶ M) (b : N ⟶ N) (f : M ⟶ N) :
    SeqData a.hom b.hom f.hom ↔
      SeqData (integerRestriction.map a).hom (integerRestriction.map b).hom
        (integerRestriction.map f).hom := by
  constructor
  · rintro ⟨hc, hb, hr, hk⟩
    refine ⟨?_, hb, ?_, ?_⟩
    · ext x
      exact LinearMap.congr_fun hc x
    · intro y
      obtain ⟨k, x, hx⟩ := hr y
      exact ⟨k, x, (integerRestriction_pow_apply b k y).trans hx⟩
    · intro x y hxy
      obtain ⟨k, h⟩ := hk x y hxy
      exact ⟨k, (integerRestriction_pow_apply a k x).trans
        (h.trans (integerRestriction_pow_apply a k y).symm)⟩
  · rintro ⟨hc, hb, hr, hk⟩
    refine ⟨?_, hb, ?_, ?_⟩
    · ext x
      exact LinearMap.congr_fun hc x
    · intro y
      obtain ⟨k, x, hx⟩ := hr y
      exact ⟨k, x, (integerRestriction_pow_apply b k y).symm.trans hx⟩
    · intro x y hxy
      obtain ⟨k, h⟩ := hk x y hxy
      exact ⟨k, (integerRestriction_pow_apply a k x).symm.trans
        (h.trans (integerRestriction_pow_apply a k y))⟩

theorem seqData_integral_iff {A B : GammaSpace.{1}}
    (hA : A.IsSpecial) (hB : B.IsSpecial) (φ : A ⟶ B)
    (v : (PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1))) _⦋0⦌) (q : ℕ) :
    SeqData (actH (ULift.{1} ℤ) A hA v q).hom
      (actH (ULift.{1} ℤ) B hB ((PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))).app _ v) q).hom
      (SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) liftedIntegerCoefficient q).hom ↔
    SeqData (integralActH A hA v q).hom
      (integralActH B hB ((PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))).app _ v) q).hom
      (SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) integralCoefficient q).hom := by
  refine (seqData_integerRestriction_iff _ _ _).trans ?_
  refine seqData_iff
    (integralHomologyIso (PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1))) q).toLinearEquiv
    (integralHomologyIso (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) q).toLinearEquiv
    (fun x => ?_) (fun y => ?_) (fun x => ?_)
  · exact congrArg (fun g => g.hom x) (integralActH_comparison A hA v q)
  · exact congrArg (fun g => g.hom y) (integralActH_comparison B hB _ q)
  · exact congrArg (fun g => g.hom x)
      (integralHomologyIso_natural (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) q)

end StableAdams.McDuffSegalGroupCompletion
