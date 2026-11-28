module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.Transported
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.EnrichedChainNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

theorem mayOperatorBarGradeAt_restrict {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌) (i : Fin (r + 1)) :
    mayOperatorBarGradeAt X ((mayOperatorBar X).map θ.op s) i =
      mayOperatorBarGradeAt X s (θ.toOrderHom i) := by
  let G := mayGradedE (selfEqDiscreteFixedSmash X)
  exact G.grade_map _ θ.op _

private theorem transportedLabel_heq {P : FixedSmashData.{1}} {A B : Type}
    [DecidableEq A] [DecidableEq B] [LinearOrder A] [LinearOrder B]
    {a₀ : A} {b₀ : B} {I I' : NatGrade A a₀} {J J' : NatGrade B b₀}
    (hI : I = I') (hJ : J = J')
    (S : RigidSubset A a₀) (T : RigidSubset B b₀)
    (h : mu I S = mu J T) (h' : mu I' S = mu J' T)
    (a : EnrOb P I) (a' : EnrOb P I') (f : EnrMor P J) (f' : EnrMor P J')
    (ha : a.1 = a'.1) (hf : f.1 = f'.1) :
    HEq (transportedLabel S T h a f) (transportedLabel S T h' a' f') := by
  subst I' J'
  have h₁ : a = a' := Subtype.ext ha
  have h₂ : f = f' := Subtype.ext hf
  subst a' f'
  rfl

set_option maxHeartbeats 650000 in
theorem mayOperatorBarLabel_restrict {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌) (i a b : Fin (r + 1)) (hab : a ≤ b)
    (t : simplexParameter r)
    (S : RigidSubset (Fin ((ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n + 1)) 0)
    (T : RigidSubset (Fin ((ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom i))).n + 1)) 0)
    (h : mu (toNG (mayOperatorBarGradeAt X ((mayOperatorBar X).map θ.op s) 0)) S =
      mu (toNG (mayOperatorBarGradeAt X ((mayOperatorBar X).map θ.op s) i)) T)
    (h' : mu (toNG (mayOperatorBarGradeAt X s (θ.toOrderHom 0))) S =
      mu (toNG (mayOperatorBarGradeAt X s (θ.toOrderHom i))) T) :
    HEq (mayOperatorBarLabel X ((mayOperatorBar X).map θ.op s) i a b hab S T h t)
      (transportedLabel S T h'
        ((mayOperatorBarEnrChain X s (θ.toOrderHom 0) (stdSimplex.map θ.toOrderHom t)).obj
          (θ.toOrderHom a))
        (KArrowCat.arr (mayOperatorBarEnrChain X s (θ.toOrderHom i) (stdSimplex.map θ.toOrderHom t))
          (θ.toOrderHom a) (θ.toOrderHom b) (θ.toOrderHom.monotone hab))) :=
  transportedLabel_heq
    (congrArg toNG (mayOperatorBarGradeAt_restrict X θ s 0))
    (congrArg toNG (mayOperatorBarGradeAt_restrict X θ s i)) S T h h' _ _ _ _
    (mayOperatorBarEnrObject_restrict X θ s 0 a t)
    (mayOperatorBarEnrArrow_restrict X θ s i a b hab t)

end StableAdams.EvenPicardSpectrum.MayRectification
