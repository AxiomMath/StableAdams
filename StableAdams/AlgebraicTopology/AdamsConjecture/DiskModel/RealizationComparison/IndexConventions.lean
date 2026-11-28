module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.ForwardRigidSection
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.InverseImageLift
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.RigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.IndexConvention
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.GradeFiber
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Index conventions of the May→row bridges, and the forward rigid lift in Graded records

* **`toNG_eq_extGrade`**: the `Vec` grade of `mayRigSObj` is the extended Graded rank of the algebraic grading
  `gradeOf (vecI I)` used by the realized rigid actions;
* **`up_nz`**: the pointed subset `S` is `up (nz S)` (`up_down`);
* `extGrade_pushRank`: the pushed Graded rank extends to the pushed grade;
* `frCastOb`, `frCastMor` (transport of forward rigid objects and arrows along an equality of grades, keeping records);
* **`frToRMOb_reindex`**, **`frToRMMor_reindex`**: under the identification `frToRMOb`, `frToRMMor`, the forward rigid lift
  `reindexFwdK` is the Graded rigid lift `rigidReindexF` (both are the May inverse image on records).
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

/-- **The `Vec` grade is the extended Graded rank of the algebraic grading.** -/
theorem toNG_eq_extGrade {n : ℕ} (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) :
    StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.toNG I = extGrade (gradeOf (vecI I)) := by
  apply Subtype.ext
  funext t
  by_cases ht : t = 0
  · subst ht
    simp only [extGrade, dite_true]
    exact I.2
  · simp only [extGrade, ht, dite_false]
    change I.1 t = I.1 ((t.pred ht).succ)
    rw [Fin.succ_pred]

/-- **`S = up (nz S)`.** -/
theorem up_nz {n : ℕ} (S : RigidSubset (Fin (n + 1)) 0) : StableAdams.ConnectiveComplexKTheory.AlgebraMay.up (nz S.carrier) = S := by
  have e : nz S.carrier = StableAdams.ConnectiveComplexKTheory.AlgebraMay.down S := by
    ext i
    simp [nz, StableAdams.ConnectiveComplexKTheory.AlgebraMay.down]
  rw [e, StableAdams.ConnectiveComplexKTheory.AlgebraMay.up_down]

/-- The pushed Graded rank extends to the pushed grade. -/
theorem extGrade_pushRank {m n : ℕ} (d : Fin (m + 1) → Fin (n + 1)) (I : JJ m → ℕ) :
    extGrade (pushRank d I) = NatGrade.push d 0 (extGrade I) := by
  apply Subtype.ext
  funext t
  by_cases ht : t = 0
  · subst ht
    simp [extGrade, NatGrade.push]
  · simp only [extGrade, ht, dite_false]
    rfl

variable {P : GradedTPC.{0}} (hC : P.ConstantSymmetry) (hpt : PointedLabels P)

/-- Transport of a forward rigid object along an equality of grades. -/
def frCastOb {n : ℕ} {G G' : NatGrade (Fin (n + 1)) 0} (e : G = G') (S : RigidSubset (Fin (n + 1)) 0)
    (a : (fwdRigidK (toFixedSmash hC hpt) G S).Ob) : (fwdRigidK (toFixedSmash hC hpt) G' S).Ob := by
  subst e; exact a

theorem frCastOb_val {n : ℕ} {G G' : NatGrade (Fin (n + 1)) 0} (e : G = G') (S : RigidSubset (Fin (n + 1)) 0)
    (a : (fwdRigidK (toFixedSmash hC hpt) G S).Ob) : (frCastOb hC hpt e S a).1.1 = a.1.1 := by
  subst e; rfl

/-- Transport of a forward rigid arrow along an equality of grades. -/
def frCastMor {n : ℕ} {G G' : NatGrade (Fin (n + 1)) 0} (e : G = G') (S : RigidSubset (Fin (n + 1)) 0)
    (f : (fwdRigidK (toFixedSmash hC hpt) G S).Mor) : (fwdRigidK (toFixedSmash hC hpt) G' S).Mor := by
  subst e; exact f

theorem frCastMor_val {n : ℕ} {G G' : NatGrade (Fin (n + 1)) 0} (e : G = G') (S : RigidSubset (Fin (n + 1)) 0)
    (f : (fwdRigidK (toFixedSmash hC hpt) G S).Mor) : (frCastMor hC hpt e S f).1.1 = f.1.1 := by
  subst e; rfl

variable (h0 : ∀ x : P.X 0, x = P.pt 0) {m n : ℕ} (d : Fin (m + 1) → Fin (n + 1)) (I : JJ m → ℕ)
  (U : RigidSubset (Fin (m + 1)) 0)

/-- **The forward rigid lift is the Graded rigid lift on objects.** -/
theorem frToRMOb_reindex (a : (FR hC hpt I U).Ob) :
    frToRMOb hC hpt (pushRank d I) (imageR d I U)
        (frCastOb hC hpt (extGrade_pushRank d I).symm _
          ((reindexFwdK (toFixedSmash hC hpt) (extGrade I) d 0 U).obMap a)) =
      (rigidReindexF P h0 hpt d I U).obMap (frToRMOb hC hpt I U a) :=
  Subtype.ext (frCastOb_val hC hpt _ _ _)

/-- **The forward rigid lift is the Graded rigid lift on arrows.** -/
theorem frToRMMor_reindex (f : (FR hC hpt I U).Mor) :
    frToRMMor hC hpt (pushRank d I) (imageR d I U)
        (frCastMor hC hpt (extGrade_pushRank d I).symm _
          ((reindexFwdK (toFixedSmash hC hpt) (extGrade I) d 0 U).morMap f)) =
      (rigidReindexF P h0 hpt d I U).morMap (frToRMMor hC hpt I U f) :=
  Subtype.ext (frCastMor_val hC hpt _ _ _)

end StableAdams.ArithmeticFractureSquare.Coherent
