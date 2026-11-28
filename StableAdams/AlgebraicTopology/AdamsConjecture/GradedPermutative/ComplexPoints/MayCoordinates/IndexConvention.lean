module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.FixedGradingModel
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.Category
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The algebraic and topological fixed-index index conventions

* `slotEquiv n : Fin n ≃ {t : Fin (n+1) // t ≠ 0}` (`t ↦ t + 1`), `gradeOf I` the grading on the nonzero slots of
  an algebraic grading `I`;
* `higherEquiv n : CompSub n ≃ HigherSubsets n` (`A ↦ {0} ∪ (A + 1)`), with
  `gradeSum (extGrade (gradeOf I)) (higherEquiv A) = μ_I(A)` (`gradeSum_higherEquiv`);
* `sEnum_univ`: the increasing enumeration of all slots is the order-preserving cast.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification

namespace StableAdams.AlgebraicPermutativeCategories

open GradedPermCat

variable {n : ℕ}

/-- The nonzero slots of `{0, …, n}`. -/
def slotEquiv (n : ℕ) : Fin n ≃ {t : Fin (n + 1) // t ≠ 0} where
  toFun a := ⟨a.succ, Fin.succ_ne_zero a⟩
  invFun t := t.1.pred t.2
  left_inv a := Fin.pred_succ a
  right_inv t := Subtype.ext (Fin.succ_pred _ t.2)

/-- The grading on the nonzero slots of an algebraic grading. -/
def gradeOf (I : Fin n → ℕ) : {t : Fin (n + 1) // t ≠ 0} → ℕ := fun t => I ((slotEquiv n).symm t)

lemma card_univ_fin : (Finset.univ : Finset (Fin n)).card = n := by simp

/-- The increasing enumeration of all slots is the order-preserving cast. -/
theorem sEnum_univ (k : Fin (Finset.univ : Finset (Fin n)).card) : sEnum Finset.univ k = Fin.cast card_univ_fin k :=
  (congrFun (Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin n))) rfl
    (f := Fin.cast card_univ_fin) (fun _ => Finset.mem_univ _) (Fin.cast_strictMono _)) k).symm

/-- The singleton blocks of `O_I` as the nonzero slots. -/
def blockSlot (n : ℕ) : Fin (Finset.univ : Finset (Fin n)).card ≃ {t : Fin (n + 1) // t ≠ 0} :=
  (finCongr card_univ_fin).trans (slotEquiv n)

theorem rI_eq (I : Fin n → ℕ) (k : Fin (Finset.univ : Finset (Fin n)).card) :
    BlockPres.rI I k = gradeOf I (blockSlot n k) := by
  show I (sEnum Finset.univ k) = I ((slotEquiv n).symm (slotEquiv n (Fin.cast card_univ_fin k)))
  rw [Equiv.symm_apply_apply, sEnum_univ]

/-! ### Comparison subsets -/

lemma zero_not_mem_map_succ (A : Finset (Fin n)) : (0 : Fin (n + 1)) ∉ A.map (Fin.succEmb n) := by
  simp [Fin.succ_ne_zero]

/-- `A ↦ {0} ∪ (A + 1)`. -/
def toHigher (A : CompSub n) : HigherSubsets n :=
  ⟨⟨insert 0 (A.1.map (Fin.succEmb n)), Finset.mem_insert_self _ _⟩, by
    show 2 ≤ ((insert 0 (A.1.map (Fin.succEmb n))).erase 0).card
    rw [Finset.erase_insert (zero_not_mem_map_succ _), Finset.card_map]
    exact A.2⟩

lemma map_preimage_succ (S : Finset (Fin (n + 1))) :
    (S.preimage Fin.succ (Fin.succ_injective _).injOn).map (Fin.succEmb n) = S.erase 0 := by
  ext x
  refine Fin.cases ?_ (fun a => ?_) x
  · simp [Fin.succ_ne_zero]
  · simp [Fin.succ_ne_zero]

/-- `T ↦ (T ∖ 0) - 1`. -/
noncomputable def ofHigher (T : HigherSubsets n) : CompSub n :=
  ⟨T.1.carrier.preimage Fin.succ (Fin.succ_injective _).injOn, by
    have := congrArg Finset.card (map_preimage_succ T.1.carrier)
    rw [Finset.card_map] at this
    rw [this]; exact T.2⟩

/-- The comparison subsets in the two conventions. -/
noncomputable def higherEquiv (n : ℕ) : CompSub n ≃ HigherSubsets n where
  toFun := toHigher
  invFun := ofHigher
  left_inv A := Subtype.ext (by ext a; simp [toHigher, ofHigher, Fin.succ_ne_zero])
  right_inv T := by
    refine Subtype.ext (RigidSubset.ext ?_)
    show insert 0 ((T.1.carrier.preimage Fin.succ (Fin.succ_injective _).injOn).map (Fin.succEmb n)) = T.1.carrier
    rw [map_preimage_succ, Finset.insert_erase T.1.base_mem]

/-- `μ_I(A) = Σ_{t ∈ {0} ∪ (A+1)} I_t`. -/
theorem gradeSum_higherEquiv (I : Fin n → ℕ) (A : CompSub n) :
    gradeSum (extGrade (gradeOf I)) (higherEquiv n A).1 = muI I A.1 := by
  show ∑ t ∈ insert 0 (A.1.map (Fin.succEmb n)), extGrade (gradeOf I) t = ∑ t ∈ A.1, I t
  rw [Finset.sum_insert (zero_not_mem_map_succ _), Finset.sum_map]
  have h0 : extGrade (gradeOf I) 0 = 0 := (extGrade (gradeOf I)).2
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  show extGrade (gradeOf I) a.succ = I a
  rw [show (a.succ : Fin (n + 1)) = ((⟨a.succ, Fin.succ_ne_zero a⟩ : {t : Fin (n + 1) // t ≠ 0}) : Fin (n + 1))
    from rfl, extGrade_coe]
  show I (Fin.pred a.succ (Fin.succ_ne_zero a)) = I a
  rw [Fin.pred_succ]

/-- The algebraic comparison enumeration as higher subsets. -/
noncomputable def compHigher (n : ℕ) : Fin (Fintype.card (CompSub n)) ≃ HigherSubsets n :=
  (compEnum n).trans (higherEquiv n)

theorem muI_compHigher (I : Fin n → ℕ) (k : Fin (Fintype.card (CompSub n))) :
    muI I (compEnum n k).1 = gradeSum (extGrade (gradeOf I)) (compHigher n k).1 :=
  (gradeSum_higherEquiv I _).symm

end StableAdams.AlgebraicPermutativeCategories
