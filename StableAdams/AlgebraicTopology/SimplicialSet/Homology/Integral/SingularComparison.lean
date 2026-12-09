module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Integral.HomologyIso
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory
open StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SimplicialModel
open scoped Simplicial

namespace StableAdams.McDuffSegalGroupCompletion

attribute [local instance 0] ULift.module

def singularIntegralHomologyEquiv (X : TopCat.{1}) (q : ℕ) :
    singH (ULift.{1} ℤ) X q ≃+
      (SSet.homology (TopCat.toSSet.obj X) integralCoefficient q : ModuleCat.{1} ℤ) :=
  (abutmentEquiv (ULift.{1} ℤ) X q).toAddEquiv.trans
    (integralHomologyIso (TopCat.toSSet.obj X) q).toLinearEquiv.toAddEquiv

theorem subsingleton_singH_iff (X : TopCat.{1}) (q : ℕ) :
    Subsingleton (singH (ULift.{1} ℤ) X q) ↔
      Subsingleton (SSet.homology (TopCat.toSSet.obj X) integralCoefficient q : ModuleCat.{1} ℤ) := by
  constructor
  · intro h
    exact ⟨fun x y => (singularIntegralHomologyEquiv X q).symm.injective
      (h.elim _ _)⟩
  · intro h
    exact ⟨fun x y => (singularIntegralHomologyEquiv X q).injective
      (h.elim _ _)⟩

end StableAdams.McDuffSegalGroupCompletion
