module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.ResetComparison
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Forward rigid objects are the Graded rigid objects

For a graded topological permutative category `P` with constant symmetry labels, pointed labels and value-unit
inversion, a rank `I` and a pointed subset `S`, the two rigidity conditions on the same coherent May records agree:

* `rigidOb_top`: every forward object of grade `I` is `rTop`-rigid (`fwdTop`);
* **`resetFwd_fwdOf`**: an `S`-rigid Graded object (singletons outside `S` the basepoints) is fixed by the
  forward reset `r_S` (`obC_resetRigid`, coordinate injectivity `obInv_obC`);
* **`rigid_of_resetFwd`**: a forward object fixed by `r_S` is `S`-rigid (`rigid_resetFwd`).

This is the object-level identification of the Graded rigid May section `rigidMay P n I S` (the target of
`realRigidK`) with the forward rigid section `fwdRigidK (toFixedSmash hC hpt) (extGrade I) S` (the sections of
`mayRigSObj`).
-/

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {P : GradedTPC.{0}} (hC : P.ConstantSymmetry) (hpt : PointedLabels P) {n : ℕ} (I : JJ n → ℕ)

/-- Every forward object of grade `I` is `rTop`-rigid. -/
theorem rigidOb_top (b : FwdOb (toFixedSmash hC hpt) (extGrade I)) :
    RigidOb P n I rTop (show MayTop P.toContPermCat (Fin (n + 1)) 0 from b.1) := by
  refine ⟨funext fun t => ?_, fun t ht => absurd (Finset.mem_univ _) ht⟩
  change P.grade (b.1.ob (single t)) = I t
  exact (b.2 (single t)).trans ((mu_single t).trans (extGrade_coe I t))

/-- A forward object as an `rTop`-rigid Graded object. -/
def fwdTop (b : FwdOb (toFixedSmash hC hpt) (extGrade I)) : rigidSet P n I rTop := ⟨b.1, rigidOb_top hC hpt I b⟩

theorem fwdOf_fwdTop (b : FwdOb (toFixedSmash hC hpt) (extGrade I)) : fwdOf hC hpt I (fwdTop hC hpt I b) = b :=
  Subtype.ext rfl

/-- **A forward object fixed by `r_S` is `S`-rigid.** -/
theorem rigid_of_resetFwd (S : RigidSubset (Fin (n + 1)) 0) (b : FwdOb (toFixedSmash hC hpt) (extGrade I))
    (hb : resetFwd S b = b) : RigidOb P n I S (show MayTop P.toContPermCat (Fin (n + 1)) 0 from b.1) := by
  have h := rigid_resetFwd hC hpt I S (fwdTop hC hpt I b)
  rw [fwdOf_fwdTop, hb] at h
  exact h

variable (hV : ∀ (f : JJ n → ℕ) (T : HigherSubsets n), ValueUnitInversion (P.G (gradeSum (extGrade f) T.1)))

theorem resetX_of_rigidY (S : RigidSubset (Fin (n + 1)) 0) (y : YP P n I) (hy : RigidY P n I S y) :
    resetX n I P S y = y := by
  change (show YP P n I from ((fun t => if t.1 ∈ S.carrier then yx P n I y t else P.pt (I t) :
    ∀ t : JJ n, P.X (I t)), yh P n I y)) = y
  refine Prod.ext (funext fun t => ?_) rfl
  by_cases ht : t.1 ∈ S.carrier
  · simp only [ht, ite_true]
    rfl
  · simp only [ht, ite_false]
    exact (hy t ht).symm

include hV in
/-- **An `S`-rigid Graded object is fixed by the forward reset `r_S`.** -/
theorem resetFwd_fwdOf (S : RigidSubset (Fin (n + 1)) 0) (a : rigidSet P n I S) :
    resetFwd S (fwdOf hC hpt I a) = fwdOf hC hpt I a := by
  have h := obC_resetRigid hC hpt I hV S a
  have e : obC hV (resetRigid hC hpt I S a) = obC hV a :=
    h.trans (Subtype.ext (resetX_of_rigidY I S _ (obC hV a).2))
  have e2 : resetRigid hC hpt I S a = a := by
    rw [← obInv_obC hV (resetRigid hC hpt I S a), e, obInv_obC]
  have e3 := congrArg Subtype.val e2
  exact Subtype.ext e3

end StableAdams.ArithmeticFractureSquare.Coherent
