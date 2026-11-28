module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.GammaLiftSquare
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized Γ-lift square as a square of rigid-section functors

* `rmCast`: the identity of a Graded rigid May section transported along equalities of grade and support, with
  `rmCast_obMap_val`, `rmCast_morMap_val`;
* **`realRigidK_fdS_rigid`**: `realFdS ; realRigidK = realRigidK ; rigidReindexF ; rmCast`, as continuous internal
  functors `|O_I|_{up U} ⋊ G_J ⟶ 𝒜^{up (d_I U)}_{d_* I}(𝐧)` (`realRigidK_fdS_obMap`, `realRigidK_fdS_morMap`,
  `gradeOf_imgGrading`, `up_dI`; `fext`);
* **`singNerve_realRigidK_fdS`**: the same on singular nerves (`singNerveMap_comp`).
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Opposite Topology
  StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.Graded

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

section Cast

variable (P : GradedTPC.{0}) (n : ℕ)

/-- The identity of a rigid May section transported along equalities of grade and support. -/
def rmCast {J J' : JJ n → ℕ} {S S' : RigidSubset (Fin (n + 1)) 0} (hJ : J = J') (hS : S = S') :
    ContArrowFunctor (rigidMay P n J S) (rigidMay P n J' S') := by
  subst hJ hS; exact ContArrowFunctor.id _

theorem rmCast_obMap_val {J J' : JJ n → ℕ} {S S' : RigidSubset (Fin (n + 1)) 0} (hJ : J = J') (hS : S = S')
    (a : (rigidMay P n J S).Ob) :
    (show rigidSet P n J' S' from (rmCast P n hJ hS).obMap a).1 = (show rigidSet P n J S from a).1 := by
  subst hJ hS; rfl

theorem rmCast_morMap_val {J J' : JJ n → ℕ} {S S' : RigidSubset (Fin (n + 1)) 0} (hJ : J = J') (hS : S = S')
    (f : (rigidMay P n J S).Mor) :
    (show subMor (mayCat P n) (rigidSet P n J' S') from (rmCast P n hJ hS).morMap f).1 =
      (show subMor (mayCat P n) (rigidSet P n J S) from f).1 := by
  subst hJ hS; rfl

end Cast

variable {P : GradedPermCat (Over SpecC)} [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] (B : BlockPres P) (hG : GroupConds P)
  {m n : ℕ} (I : Fin m → ℕ) (d : StableAdams.AlgebraicPermutativeCategories.PtMap m n)
  (hVm : ∀ (f : {t : Fin (m + 1) // t ≠ 0} → ℕ) (T : HigherSubsets m),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
  (hVn : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
  (hpt : PointedLabels (B.RR hG))
  (hWYm : IsWeakHausdorff (YP (B.RR hG) m (gradeOf I))) (hWMm : IsWeakHausdorff (MP (B.RR hG) m (gradeOf I)))
  (hWYn : IsWeakHausdorff (YP (B.RR hG) n (gradeOf (imgGrading I d))))
  (hWMn : IsWeakHausdorff (MP (B.RR hG) n (gradeOf (imgGrading I d))))
  (h0 : ∀ x : (B.RR hG).X 0, x = (B.RR hG).pt 0)

/-- **The realized Γ-lift square of rigid-section functors.** -/
theorem realRigidK_fdS_rigid (U : Finset (Fin m)) :
    (realFdS B hG I d hVm hVn hpt hWYm hWMm hWYn hWMn U).comp
        (realRigidK B hG (imgGrading I d) hVn hpt (up (dI I d U)) hWYn hWMn) =
      (realRigidK B hG I hVm hpt (up U) hWYm hWMm).comp
        ((rigidReindexF (B.RR hG) h0 hpt (ptLift d) (gradeOf I) (up U)).comp
          (rmCast (B.RR hG) n (gradeOf_imgGrading I d).symm (up_dI I d U).symm)) := by
  refine fext (fun y => Subtype.ext ?_) (fun p => Subtype.ext ?_)
  · refine (realRigidK_fdS_obMap B hG I d hVm hVn hpt hWYm hWMm hWYn hWMn U y).trans ?_
    exact (rmCast_obMap_val (B.RR hG) n (gradeOf_imgGrading I d).symm (up_dI I d U).symm
      ((rigidReindexF (B.RR hG) h0 hpt (ptLift d) (gradeOf I) (up U)).obMap
        ((realRigidK B hG I hVm hpt (up U) hWYm hWMm).obMap y))).symm
  · refine (realRigidK_fdS_morMap B hG I d hVm hVn hpt hWYm hWMm hWYn hWMn U p).trans ?_
    exact (rmCast_morMap_val (B.RR hG) n (gradeOf_imgGrading I d).symm (up_dI I d U).symm
      ((rigidReindexF (B.RR hG) h0 hpt (ptLift d) (gradeOf I) (up U)).morMap
        ((realRigidK B hG I hVm hpt (up U) hWYm hWMm).morMap p))).symm

/-- **On singular nerves.** -/
theorem singNerve_realRigidK_fdS (U : Finset (Fin m)) :
    (realFdS B hG I d hVm hVn hpt hWYm hWMm hWYn hWMn U).singNerveMap ≫
        (realRigidK B hG (imgGrading I d) hVn hpt (up (dI I d U)) hWYn hWMn).singNerveMap =
      (realRigidK B hG I hVm hpt (up U) hWYm hWMm).singNerveMap ≫
        (rigidReindexF (B.RR hG) h0 hpt (ptLift d) (gradeOf I) (up U)).singNerveMap ≫
          (rmCast (B.RR hG) n (gradeOf_imgGrading I d).symm (up_dI I d U).symm).singNerveMap := by
  rw [← ContArrowFunctor.singNerveMap_comp, ← ContArrowFunctor.singNerveMap_comp,
    ← ContArrowFunctor.singNerveMap_comp, realRigidK_fdS_rigid B hG I d hVm hVn hpt hWYm hWMm hWYn hWMn h0 U]

end StableAdams.ArithmeticFractureSquare.Coherent
