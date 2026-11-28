module

public import Mathlib.Basic.Complex.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Discrete
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial AlgebraicGeometry
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.TeichFrob
open StableAdams.ArithmeticFractureSquare.RigidReedyU

open StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.EtaleHomotopyType

noncomputable section

set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneUpstreamIntegralRank

open RankOneFractureZero

private def castGrade : ULift.{1} ℕ →+ ULift.{1} ℤ where
  toFun n := ⟨(n.down : ℤ)⟩
  map_zero' := rfl
  map_add' a b := by
    apply ULift.ext
    exact Nat.cast_add a.down b.down

private def castVec (X : FinPt) (a : MonoidGamma.Vec (ULift.{1} ℕ) X) :
    MonoidGamma.Vec (ULift.{1} ℤ) X :=
  ⟨fun i => castGrade (a.1 i), by
    change castGrade (a.1 0) = 0
    rw [a.2, map_zero]⟩

private theorem castVec_push {X Y : FinPt} (f : X ⟶ Y)
    (a : MonoidGamma.Vec (ULift.{1} ℕ) X) :
    MonoidGamma.push f (castVec X a) = castVec Y (MonoidGamma.push f a) := by
  apply Subtype.ext
  funext i
  by_cases hi : i = 0
  · simp [MonoidGamma.push, castVec, hi]
  · rw [MonoidGamma.push_apply_ne _ _ hi]
    change _ = castGrade ((MonoidGamma.push f a).1 i)
    rw [MonoidGamma.push_apply_ne _ _ hi, map_sum]
    rfl

abbrev integralGamma : GammaSpace.{1} :=
  MonoidGamma.gammaSpace (ULift.{1} ℤ)

private def castGamma : natU.{1} ⟶ integralGamma where
  hom :=
    { app X :=
        { app _ := ⟨castVec X, Subtype.ext (funext fun _ => map_zero castGrade)⟩
          naturality _ _ _ := Pointed.Hom.ext rfl }
      naturality _ _ f :=
        NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun a => (castVec_push f a).symm)) }

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (StableAdams.AlgebraicPermutativeCategories.constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (StableAdams.AlgebraicPermutativeCategories.constSpec ℂ))))

local notation "G" => base p E eP eS eE e₁ e₃

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneUpstreamIntegralRank
