module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.RigidLocus
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RigidSection.MayMapFactorization
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ConstantSymmetry
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.RowsPointedMaps
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.Naturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized May objects: lowering composition and the pointed May maps

* **`insQ_retrQ_comp`** (generic, realized May objects): the realized lowering composes by intersection,
  `ins_{A'} ∘ retr_{A'} ∘ ins_A ∘ retr_A = ins_{A ∩ A'} ∘ retr_{A ∩ A'}` on `|O_I|`, coordinatewise from
  `oIFiber_insQ_retrQ`, `insQ_rigid` and `oIFiber_ext`;
* **`fdQ_lowerQ`**, **`hdQ_lowerQ`** (constant symmetry labels): the realized May object map, after the retraction
  to `d_I(R)`, and the realized label map ignore the lowering to `R` (`Fd_lower`, `Hd_lower` at the full
  support, on coend generators);
* **`fdQ_insQ_rigid`**: the realized May object map carries the `R`-rigid locus into the `d_I(R)`-rigid locus
  (`Fd_rigid`).
-/

open CategoryTheory AlgebraicGeometry Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.AlgebraicPermutativeCategories
  StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

theorem mem_up_inter {n : ℕ} {A A' : Finset (Fin n)} {a : Fin (n + 1)} (ha : a ≠ 0) :
    a ∈ (up (A ∩ A')).carrier ↔ a ∈ (up A).carrier ∧ a ∈ (up A').carrier := by
  rw [← Fin.succ_pred a ha, succ_mem_up, succ_mem_up, succ_mem_up, Finset.mem_inter]

section Gen

variable {P : StableAdams.AlgebraicPermutativeCategories.GradedPermCat (Over SpecC)} (B : StableAdams.AlgebraicPermutativeCategories.BlockPres P) (hG : StableAdams.AlgebraicPermutativeCategories.GroupConds P) {n : ℕ} (I : Fin n → ℕ)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

include B hG in
/-- **The realized lowering composes by intersection.** -/
theorem insQ_retrQ_comp (A A' : Finset (Fin n)) (y : OIQ P I) :
    insQ I A' (retrQ I A' (insQ I A (retrQ I A y))) = insQ I (A ∩ A') (retrQ I (A ∩ A') y) := by
  apply (B.oIFiber hG I).injective
  refine RealizedMay.oIFiber_ext B hG I (fun t' => ?_) ?_
  · have ht0 : t'.1 ≠ 0 := t'.2
    by_cases h' : t'.1 ∈ (up A').carrier
    · by_cases h : t'.1 ∈ (up A).carrier
      · rw [(oIFiber_insQ_retrQ B hG I A' _).2 t' h', (oIFiber_insQ_retrQ B hG I A y).2 t' h,
          (oIFiber_insQ_retrQ B hG I (A ∩ A') y).2 t' ((mem_up_inter ht0).2 ⟨h, h'⟩)]
      · rw [(oIFiber_insQ_retrQ B hG I A' _).2 t' h', insQ_rigid B hG I A _ t' h,
          insQ_rigid B hG I (A ∩ A') _ t' (fun hh => h ((mem_up_inter ht0).1 hh).1)]
    · rw [insQ_rigid B hG I A' _ t' h', insQ_rigid B hG I (A ∩ A') _ t' (fun hh => h' ((mem_up_inter ht0).1 hh).2)]
  · rw [(oIFiber_insQ_retrQ B hG I A' _).1, (oIFiber_insQ_retrQ B hG I A y).1,
      (oIFiber_insQ_retrQ B hG I (A ∩ A') y).1]

end Gen

section Fd

open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay
  CartesianMonoidalCategory

variable {P : StableAdams.AlgebraicPermutativeCategories.GradedPermCat (Over SpecC)} (B : StableAdams.AlgebraicPermutativeCategories.BlockPres P) {n m : ℕ} (I : Fin m → ℕ)
  (d : StableAdams.AlgebraicPermutativeCategories.PtMap m n)

/-- Scheme-level lowering naturality of `F_d` at the full support (`Fd_lower`). -/
theorem retr_ins_Fd_retr (hcs : StableAdams.AlgebraicPermutativeCategories.ConstSymm P) (s : SimplexCategoryᵒᵖ) (R : Finset (Fin m)) :
    P.retr I s (Finset.subset_univ R) ≫ P.ins I s R Finset.univ ≫ Fd P s I d ≫
        P.retr (imgGrading I d) s (Finset.subset_univ (dI I d R)) =
      Fd P s I d ≫ P.retr (imgGrading I d) s (Finset.subset_univ (dI I d R)) := by
  have h := StableAdams.AlgebraicPermutativeCategories.GradedPermCat.Fd_lower (s := s) (I := I) d hcs (Finset.subset_univ R)
  rw [StableAdams.AlgebraicPermutativeCategories.GradedPermCat.ins_self, Category.id_comp, Category.assoc,
    StableAdams.AlgebraicPermutativeCategories.GradedPermCat.retr_comp] at h
  exact h.symm

/-- **The realized May object map commutes with the realized lowering** (constant symmetry labels). -/
theorem fdQ_lowerQ (hcs : StableAdams.AlgebraicPermutativeCategories.ConstSymm P) (R : Finset (Fin m)) (y : OIQ P I) :
    insQ (imgGrading I d) (dI I d R) (retrQ (imgGrading I d) (dI I d R) (fdQ I d (insQ I R (retrQ I R y)))) =
      insQ (imgGrading I d) (dI I d R) (retrQ (imgGrading I d) (dI I d R) (fdQ I d y)) := by
  induction y using TopReal.qk_induction with
  | h s o t =>
  change WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P (imgGrading I d) Finset.univ)) s
      (ptFunctor.map (P.ins (imgGrading I d) (op s) (dI I d R) Finset.univ)
        (ptFunctor.map (P.retr (imgGrading I d) (op s) (Finset.subset_univ (dI I d R)))
          (ptFunctor.map (Fd P (op s) I d) (ptFunctor.map (P.ins I (op s) R Finset.univ)
            (ptFunctor.map (P.retr I (op s) (Finset.subset_univ R)) o))))) t) =
    WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P (imgGrading I d) Finset.univ)) s
      (ptFunctor.map (P.ins (imgGrading I d) (op s) (dI I d R) Finset.univ)
        (ptFunctor.map (P.retr (imgGrading I d) (op s) (Finset.subset_univ (dI I d R)))
          (ptFunctor.map (Fd P (op s) I d) o))) t)
  congr 2
  apply (ptE _).injective
  change ((((ptE (P.OIS I (op s) Finset.univ) o ≫ P.retr I (op s) (Finset.subset_univ R)) ≫ P.ins I (op s) R Finset.univ) ≫ Fd P (op s) I d) ≫
      P.retr (imgGrading I d) (op s) (Finset.subset_univ (dI I d R))) ≫
        P.ins (imgGrading I d) (op s) (dI I d R) Finset.univ =
    ((ptE (P.OIS I (op s) Finset.univ) o ≫ Fd P (op s) I d) ≫
      P.retr (imgGrading I d) (op s) (Finset.subset_univ (dI I d R))) ≫
      P.ins (imgGrading I d) (op s) (dI I d R) Finset.univ
  have k := congrArg (ptE (P.OIS I (op s) Finset.univ) o ≫ · ≫ P.ins (imgGrading I d) (op s) (dI I d R) Finset.univ)
    (retr_ins_Fd_retr I d hcs (op s) R)
  simpa only [Category.assoc] using k

/-- **The realized May object map preserves rigidity** (`Fd_rigid`). -/
theorem fdQ_insQ_rigid (hpt : P.BasepointFixed) (R : Finset (Fin m)) (x : StableAdams.SimplicialSpaceRealization.Qk (anSO (OIsimp P I R))) :
    insQ (imgGrading I d) (dI I d R) (retrQ (imgGrading I d) (dI I d R) (fdQ I d (insQ I R x))) =
      fdQ I d (insQ I R x) := by
  induction x using TopReal.qk_induction with
  | h s o t =>
  change WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P (imgGrading I d) Finset.univ)) s
      (ptFunctor.map (P.ins (imgGrading I d) (op s) (dI I d R) Finset.univ)
        (ptFunctor.map (P.retr (imgGrading I d) (op s) (Finset.subset_univ (dI I d R)))
          (ptFunctor.map (Fd P (op s) I d) (ptFunctor.map (P.ins I (op s) R Finset.univ) o)))) t) =
    WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P (imgGrading I d) Finset.univ)) s
      (ptFunctor.map (Fd P (op s) I d) (ptFunctor.map (P.ins I (op s) R Finset.univ) o)) t)
  congr 2
  apply (ptE _).injective
  change (((ptE (P.OIS I (op s) R) o ≫ P.ins I (op s) R Finset.univ) ≫ Fd P (op s) I d) ≫
      P.retr (imgGrading I d) (op s) (Finset.subset_univ (dI I d R))) ≫
        P.ins (imgGrading I d) (op s) (dI I d R) Finset.univ =
    (ptE (P.OIS I (op s) R) o ≫ P.ins I (op s) R Finset.univ) ≫ Fd P (op s) I d
  have k := congrArg (ptE (P.OIS I (op s) R) o ≫ ·) (StableAdams.AlgebraicPermutativeCategories.GradedPermCat.Fd_rigid (s := op s) (I := I) d hpt R)
  simpa only [Category.assoc] using k.symm

/-- **The realized label map ignores the lowering** (`Hd_lower`; constant symmetry labels). -/
theorem hdQ_lowerQ [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
    [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] (hcs : StableAdams.AlgebraicPermutativeCategories.ConstSymm P)
    (R : Finset (Fin m)) (y : OIQ P I) (g : Pt (P.KI I).hom) :
    hdQ B I d (insQ I R (retrQ I R y)) g = hdQ B I d y g := by
  induction y using TopReal.qk_induction with
  | h s o t =>
  refine (hdQ_mk B I d s (ptFunctor.map (P.ins I (op s) R Finset.univ)
    (ptFunctor.map (P.retr I (op s) (Finset.subset_univ R)) o)) t g).trans
    (Eq.trans ?_ (hdQ_mk B I d s o t g).symm)
  congr 1
  change lift ((ptE (P.OIS I (op s) Finset.univ) o ≫ P.retr I (op s) (Finset.subset_univ R)) ≫
    P.ins I (op s) R Finset.univ) (ptE _ g) ≫ Hd P (op s) I d = lift (ptE (P.OIS I (op s) Finset.univ) o) (ptE _ g) ≫ Hd P (op s) I d
  have k := StableAdams.AlgebraicPermutativeCategories.GradedPermCat.Hd_lower (s := op s) (I := I) d hcs (Finset.subset_univ R)
  rw [StableAdams.AlgebraicPermutativeCategories.GradedPermCat.ins_self, Category.comp_id] at k
  calc lift ((ptE (P.OIS I (op s) Finset.univ) o ≫ P.retr I (op s) (Finset.subset_univ R)) ≫
        P.ins I (op s) R Finset.univ) (ptE _ g) ≫ Hd P (op s) I d
      = lift (ptE (P.OIS I (op s) Finset.univ) o) (ptE _ g) ≫
          (lift (fst _ _ ≫ P.retr I (op s) (Finset.subset_univ R) ≫ P.ins I (op s) R Finset.univ) (snd _ _) ≫
            Hd P (op s) I d) := by
        rw [← Category.assoc]; congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp
    _ = lift (ptE (P.OIS I (op s) Finset.univ) o) (ptE _ g) ≫ (lift (fst _ _) (snd _ _) ≫ Hd P (op s) I d) := by
        rw [k]
    _ = _ := by rw [← Category.assoc]; congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp

end Fd

end StableAdams.SectionedFibrationClassification.FracQ
