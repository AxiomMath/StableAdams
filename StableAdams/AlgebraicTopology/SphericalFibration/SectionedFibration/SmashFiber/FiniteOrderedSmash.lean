module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.OrderedTree
import StableAdams.Topology.CWComplex.Classical.FlatSmashPower
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology Set
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SmashPerm
open StableAdams.ConnectiveComplexKTheory.ContData
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

variable (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u})
  {A : Type} [Fintype A] [LinearOrder A] [Nonempty A]
  (I : A → ℕ) (hI : ∀ a, 0 < I a)

def positiveOrder : Fin (Fintype.card A - 1 + 1) ≃o A :=
  Fintype.orderIsoFinOfCardEq A (Nat.sub_add_cancel Fintype.card_pos).symm

def orderedGrades (i : Fin (Fintype.card A - 1 + 1)) : ℕ :=
  I (positiveOrder (A := A) i) - 1

include hI in
theorem orderedGrade_eq (i : Fin (Fintype.card A - 1 + 1)) :
    orderedGrades I i + 1 = I (positiveOrder (A := A) i) :=
  Nat.sub_add_cancel (hI _)

include hI in
theorem orderedGrades_sum :
    (∑ i, (orderedGrades I i + 1)) = ∑ a, I a := by
  calc
    _ = ∑ i, I (positiveOrder (A := A) i) :=
      Finset.sum_congr rfl (fun i _ => orderedGrade_eq I hI i)
    _ = _ := Equiv.sum_comp (positiveOrder (A := A)).toEquiv I

def rankFamily (a : A) : PSpace.{u} := ⟨RV X (I a), rpt X (I a)⟩

include hI in
theorem orderedRankFamily :
    rankFamily X I ∘ (positiveOrder (A := A)) =
      fun i => (⟨RV X (orderedGrades I i + 1), rpt X (orderedGrades I i + 1)⟩ : PSpace.{u}) := by
  funext i
  exact congrArg (fun k => (⟨RV X k, rpt X k⟩ : PSpace.{u})) (orderedGrade_eq I hI i).symm

def finiteOrderedHomeo : Flat (rankFamily X I) ≃ₜ RV X (∑ a, I a) :=
  (Flat.permHomeo (rankFamily X I) (positiveOrder (A := A)).toEquiv).trans
    ((Flat.congrHomeo (orderedRankFamily X I hI)).trans
      ((GradeTree.orderedFlatHomeo X (Fintype.card A - 1) (orderedGrades I)).trans
        (GradeTree.rankCast X (orderedGrades_sum I hI))))

def orderedRankTuple (v : ∀ a, RV X (I a)) :
    ∀ i, RV X (orderedGrades I i + 1) :=
  fun i => castPt (congrFun (orderedRankFamily X I hI) i)
    (v (positiveOrder (A := A) i))

def finiteOrderedTensor (v : ∀ a, RV X (I a)) : RV X (∑ a, I a) :=
  GradeTree.rankCast X (orderedGrades_sum I hI)
    (GradeTree.rankCast X (GradeTree.ordered_rank (Fintype.card A - 1) (orderedGrades I))
      (GradeTree.tensor X (GradeTree.ordered (Fintype.card A - 1) (orderedGrades I))
        (fun j => castPt
          (GradeTree.ordered_family X (Fintype.card A - 1) (orderedGrades I) j).symm
          (orderedRankTuple X I hI v
            (GradeTree.orderedIndex X (Fintype.card A - 1) (orderedGrades I) j)))))

theorem finiteOrderedHomeo_mk (v : ∀ a, RV X (I a)) :
    finiteOrderedHomeo X I hI (Flat.mk (F := rankFamily X I) v) =
      finiteOrderedTensor X I hI v := by
  exact (congrArg (fun z => GradeTree.rankCast X (orderedGrades_sum I hI)
    (GradeTree.orderedFlatHomeo X (Fintype.card A - 1) (orderedGrades I) z))
    (Flat.congrHomeo_mk (orderedRankFamily X I hI)
      (fun i => v (positiveOrder (A := A) i)))).trans
    (congrArg (GradeTree.rankCast X (orderedGrades_sum I hI))
      (GradeTree.orderedFlatHomeo_mk X (Fintype.card A - 1) (orderedGrades I)
        (orderedRankTuple X I hI v)))

theorem finiteOrderedHomeo_point :
    finiteOrderedHomeo X I hI (Flat.base (rankFamily X I)) = rpt X (∑ a, I a) := by
  exact (congrArg (fun z => GradeTree.rankCast X (orderedGrades_sum I hI)
    (GradeTree.orderedFlatHomeo X (Fintype.card A - 1) (orderedGrades I) z))
    (StableAdams.ArithmeticFractureSquare.CWFlatSmash.congrHomeo_base (orderedRankFamily X I hI))).trans
    ((congrArg (GradeTree.rankCast X (orderedGrades_sum I hI))
      (GradeTree.orderedFlatHomeo_point X (Fintype.card A - 1) (orderedGrades I))).trans
      (GradeTree.rankCast_point X (orderedGrades_sum I hI)))

end StableAdams.SectionedSmashFibration
