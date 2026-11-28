module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.BlockPositions
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.FiniteOrderedSmash
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.QuotientFiber
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.ArithmeticFractureSquare.NDR StableAdams.SimplicialSpaceRealization
open StableAdams.ArithmeticFractureSquare.StrictFibreGluing
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

variable {n m : ℕ} (d : Fin (n + 1) → Fin (m + 1)) (I : Fin (n + 1) → ℕ)
  (s : Fin (m + 1)) (hd : d 0 = 0) (hs : s ≠ 0)
  (hp : 0 < ∑ a ∈ Finset.univ.filter (fun a => d a = s), I a)
  (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u})

def blockFlatHomeo :
    coordinateQuotient (realizedFactors X (fun i => I i.succ)) (blockSubset d s) (blockCollapse d I s) ≃ₜ
      Flat (positiveFamily (blockSubset d s) (blockPositive d I s)
        (realizedFactors X (fun i => I i.succ))) := by
  letI := blockPos_nonempty d I s hd hs hp
  exact (collapseCongr (congrArg
      (fun C => C.sup (piece (Ffun (realizedFactors X (fun i => I i.succ))) (blockSubset d s)))
        (blockCollapse_positive d I s hd hs hp))).trans
    (positiveCoordinateQuotientHomeo (blockSubset d s) (blockPositive d I s)
      (realizedFactors X (fun i => I i.succ)) (block_zero_factor d I s X)
      (blockPositive_subset d I s) (blockPositive_nonzero d I s hd hs))

theorem blockFlatHomeo_left
    (x : Fobj (realizedFactors X (fun i => I i.succ)) (blockSubset d s)) :
    blockFlatHomeo d I s hd hs hp X (Pushout.inB _ x) =
      Flat.mk (F := positiveFamily (blockSubset d s) (blockPositive d I s)
        (realizedFactors X (fun i => I i.succ)))
          (fun j => coord (realizedFactors X (fun i => I i.succ)) x j.val) := by
  let : Nonempty (BlockPos d I s) := blockPos_nonempty d I s hd hs hp
  exact (congrArg (positiveCoordinateQuotientHomeo (blockSubset d s) (blockPositive d I s)
    (realizedFactors X (fun i => I i.succ)) (block_zero_factor d I s X)
    (blockPositive_subset d I s) (blockPositive_nonzero d I s hd hs))
    (collapseCongr_left (congrArg
      (fun C => C.sup (piece (Ffun (realizedFactors X (fun i => I i.succ))) (blockSubset d s)))
        (blockCollapse_positive d I s hd hs hp)) x)).trans rfl

def blockCoordinateHomeo :
    coordinateQuotient (realizedFactors X (fun i => I i.succ)) (blockSubset d s) (blockCollapse d I s) ≃ₜ
      RV X (∑ a ∈ Finset.univ.filter (fun a => d a = s), I a) := by
  letI := blockPos_nonempty d I s hd hs hp
  exact (blockFlatHomeo d I s hd hs hp X).trans
    ((finiteOrderedHomeo X (fun j : BlockPos d I s => I j.val.val.succ)
      (blockPos_grade_pos d I s)).trans (GradeTree.rankCast X (blockPos_grade_sum d I s hd hs)))

def blockTensor (x : Fobj (realizedFactors X (fun i => I i.succ)) (blockSubset d s)) :
    RV X (∑ a ∈ Finset.univ.filter (fun a => d a = s), I a) := by
  letI := blockPos_nonempty d I s hd hs hp
  exact GradeTree.rankCast X (blockPos_grade_sum d I s hd hs)
    (finiteOrderedTensor X (fun j : BlockPos d I s => I j.val.val.succ)
      (blockPos_grade_pos d I s) (fun j => coord (realizedFactors X (fun i => I i.succ)) x j.val))

theorem blockCoordinateHomeo_left
    (x : Fobj (realizedFactors X (fun i => I i.succ)) (blockSubset d s)) :
    blockCoordinateHomeo d I s hd hs hp X (Pushout.inB _ x) = blockTensor d I s hd hs hp X x := by
  let : Nonempty (BlockPos d I s) := blockPos_nonempty d I s hd hs hp
  exact (congrArg (fun z => GradeTree.rankCast X (blockPos_grade_sum d I s hd hs)
    (finiteOrderedHomeo X (fun j : BlockPos d I s => I j.val.val.succ)
      (blockPos_grade_pos d I s) z))
    (blockFlatHomeo_left d I s hd hs hp X x)).trans
    (congrArg (GradeTree.rankCast X (blockPos_grade_sum d I s hd hs))
      (finiteOrderedHomeo_mk X (fun j : BlockPos d I s => I j.val.val.succ)
        (blockPos_grade_pos d I s) _))

variable (F : Rig n ⥤ SSet.{u}) (b : Bse (F ⋙ SSet.toTop))
  (η : Ffun (realizedFactors X (fun i => I i.succ)) ⟶ fibreDiagram (F ⋙ SSet.toTop) b)

def positiveBlockComparison :
    C(RV X (∑ a ∈ Finset.univ.filter (fun a => d a = s), I a),
      StableAdams.ArithmeticFractureSquare.FiniteRigidQuotient.RealizedFibre F (blockSubset d s) (blockCollapse d I s) b) :=
  (actualFibreComparison F b (blockSubset d s) (blockCollapse d I s)
    (realizedFactors X (fun i => I i.succ)) η (fun _ => blockCollapse_valid d I s)).comp
    ((blockCoordinateHomeo d I s hd hs hp X).symm : C(_, _))

theorem positiveBlockComparison_weak
    (hη : ∀ V : Rig n, V.carrier ⊆ (blockSubset d s).carrier →
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (η.app V).hom) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (positiveBlockComparison d I s hd hs hp X F b η) :=
  (actualFibreComparison_weak F b (blockSubset d s) (blockCollapse d I s)
    (realizedFactors X (fun i => I i.succ)) η (fun _ => blockCollapse_valid d I s) hη).comp
    (isWeak_of_homeomorph (blockCoordinateHomeo d I s hd hs hp X).symm)

theorem positiveBlockComparison_tensor
    (x : Fobj (realizedFactors X (fun i => I i.succ)) (blockSubset d s)) :
    (positiveBlockComparison d I s hd hs hp X F b η (blockTensor d I s hd hs hp X x)).val =
      SSet.toTop.map
        (StableAdams.ArithmeticFractureSquare.FiniteRigidQuotient.quotientMap F (blockSubset d s) (blockCollapse d I s))
          (η.app (blockSubset d s) x).val := by
  rw [← blockCoordinateHomeo_left d I s hd hs hp X x]
  change (actualFibreComparison _ _ _ _ _ _ _
    ((blockCoordinateHomeo d I s hd hs hp X).symm
      (blockCoordinateHomeo d I s hd hs hp X (Pushout.inB _ x)))).val = _
  rw [Homeomorph.symm_apply_apply]
  exact actualFibreComparison_left F b _ _ _ η _ x

end StableAdams.SectionedSmashFibration
