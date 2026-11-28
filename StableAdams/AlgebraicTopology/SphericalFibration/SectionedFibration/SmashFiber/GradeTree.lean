module

public import StableAdams.Topology.Category.CGWH.Smash.Iterated.CWComplex
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.RealizedSmashPower
import StableAdams.Topology.CWComplex.Classical.FlatSmashPower
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology Set
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.ArithmeticFractureSquare.CWFlatSmash
open StableAdams.ConnectiveComplexKTheory.ContData
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

inductive GradeTree where
  | leaf (n : ℕ)
  | node (l r : GradeTree)

namespace GradeTree

def rank : GradeTree → ℕ
  | leaf n => n + 1
  | node l r => l.rank + r.rank

theorem rank_pos : ∀ T : GradeTree, 0 < T.rank
  | leaf _ => Nat.succ_pos _
  | node l _r => Nat.add_pos_left (rank_pos l) _

variable (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u})

def space : GradeTree → STree.{u}
  | leaf n => STree.leaf ⟨RV X (n + 1), rpt X (n + 1)⟩
  | node l r => STree.node (space l) (space r)

theorem allCW : ∀ T : GradeTree, (space X T).AllCW
  | leaf n => leaf_allCW ⟨RV X (n + 1), rpt X (n + 1)⟩
  | node l r => ⟨allCW l, allCW r⟩

def positiveBinary (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    RV X (i + j) ≃ₜ TopSmash (rpt X i) (rpt X j) := by
  cases i with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ i =>
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ hj)
    | succ j => exact eP X i j

theorem positiveBinary_tensor (i j : ℕ) (hi : 0 < i) (hj : 0 < j)
    (x : RV X i) (y : RV X j) :
    positiveBinary X i j hi hj (tV X x y) = TopSmash.mk (kpair x y) := by
  cases i with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ i =>
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ hj)
    | succ j => exact eP_tV i j x y

theorem positiveBinary_point (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    positiveBinary X i j hi hj (rpt X (i + j)) =
      TopSmash.mk (kpair (rpt X i) (rpt X j)) := by
  rw [← tV_pt_pt i j]
  exact positiveBinary_tensor X i j hi hj _ _

def comparison : (T : GradeTree) →
    {e : (space X T).eval.X ≃ₜ RV X T.rank // e (space X T).eval.pt = rpt X T.rank}
  | leaf n => ⟨Homeomorph.refl _, rfl⟩
  | node l r =>
    let el := comparison l
    let er := comparison r
    ⟨(TopSmash.mapHomeo el.val er.val el.property er.property).trans
      (positiveBinary X l.rank r.rank l.rank_pos r.rank_pos).symm, by
      change (positiveBinary X l.rank r.rank l.rank_pos r.rank_pos).symm
        (TopSmash.mk (kpair (el.val (space X l).eval.pt) (er.val (space X r).eval.pt))) = _
      rw [el.property, er.property]
      exact (positiveBinary X l.rank r.rank l.rank_pos r.rank_pos).symm_apply_eq.2
        (positiveBinary_point X l.rank r.rank l.rank_pos r.rank_pos).symm⟩

def tensor : (T : GradeTree) → STree.Tup (space X T) → RV X T.rank
  | leaf _, p => p PUnit.unit
  | node l r, p => tV X (tensor l (fun i => p (.inl i))) (tensor r (fun i => p (.inr i)))

theorem comparison_flatten : ∀ (T : GradeTree) (p : STree.Tup (space X T)),
    (comparison X T).val ((space X T).flatten p) = tensor X T p
  | leaf _, _ => rfl
  | node l r, p => by
    change (positiveBinary X l.rank r.rank l.rank_pos r.rank_pos).symm
      (TopSmash.mk (kpair ((comparison X l).val ((space X l).flatten (fun i => p (.inl i))))
        ((comparison X r).val ((space X r).flatten (fun i => p (.inr i)))))) = _
    rw [comparison_flatten l, comparison_flatten r]
    exact (positiveBinary X l.rank r.rank l.rank_pos r.rank_pos).symm_apply_eq.2
      (positiveBinary_tensor X l.rank r.rank l.rank_pos r.rank_pos _ _).symm

def flatHomeo (T : GradeTree) :
    Flat (space X T).fam ≃ₜ RV X T.rank :=
  ((space X T).flatHomeo (STree.allCG_of_allCW _ (allCW X T))).trans (comparison X T).val

theorem flatHomeo_mk (T : GradeTree) (p : STree.Tup (space X T)) :
    flatHomeo X T (Flat.mk p) = tensor X T p :=
  comparison_flatten X T p

theorem flatHomeo_point (T : GradeTree) :
    flatHomeo X T (Flat.base (space X T).fam) = rpt X T.rank := by
  change (comparison X T).val
    ((space X T).flatHomeo _ (Flat.base (space X T).fam)) = _
  rw [STree.flatHomeo_base]
  exact (comparison X T).property

end GradeTree
end StableAdams.SectionedSmashFibration
