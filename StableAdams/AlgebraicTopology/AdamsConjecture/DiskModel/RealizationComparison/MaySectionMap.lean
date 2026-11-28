module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.ForwardRigidLift
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.GammaLiftSquareFunctor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The May side of the bridges and its Γ-lift

For the realized permutative category `B.RR hG` with constant symmetry `hC` and pointed labels `hpt`:

* **`psiSec J S`**: the sections `sdiag N(𝓜^S_{gradeOf J})` of `mayRigSObj` go to the singular nerve of
  the realized rigid action category `|O_J|_S ⋊ G_J`: the section isomorphism followed by the inverse of the
  singular-nerve isomorphism of `realRigidK` (`isIso_realRigidK_nerve`);
* `frCast2`, `frCast2_nerveIso`: transport of forward rigid sections along grade and support equalities;
* **`psiSec_fdS`**: `psiSec` intertwines the forward rigid lift `reindexFwdK` (the `mayRigS` lift), with
  its grade/support transports, and the realized pointed May functor `realFdS` (`singNerve_realRigidK_fdS`, `nerveIso_reindex`).
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Opposite Topology
  StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.SectionedFibrationClassification.GradedTPC

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

section Cast2

variable {Q : GradedTPC.{0}} (hC : Q.ConstantSymmetry) (hpt : PointedLabels Q) {n : ℕ}

/-- Transport of a forward rigid section along equalities of grade and support. -/
def frCast2 {J J' : JJ n → ℕ} {S S' : RigidSubset (Fin (n + 1)) 0} (hJ : J = J') (hS : S = S') :
    KBar.KArrowFunctor (FR hC hpt J S) (FR hC hpt J' S') := by
  subst hJ hS; exact KSub.idF _

theorem frCast2_nerveIso (hV : ∀ (f : JJ n → ℕ) (T : HigherSubsets n), ValueUnitInversion (Q.G (gradeSum (extGrade f) T.1)))
    {J J' : JJ n → ℕ} {S S' : RigidSubset (Fin (n + 1)) 0} (hJ : J = J') (hS : S = S') :
    (frCast2 hC hpt hJ hS).nerveMap ≫ (nerveIso hC hpt J' hV S').hom =
      (nerveIso hC hpt J hV S).hom ≫ (rmCast Q n hJ hS).nerveMap := by
  subst hJ hS; rfl

end Cast2

variable {P : GradedPermCat (Over SpecC)} [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] (B : BlockPres P) (hG : GroupConds P)
  (hC : (B.RR hG).ConstantSymmetry) (hpt : PointedLabels (B.RR hG))

/-- **The May side of the bridge**: forward rigid sections to the realized rigid action nerve. -/
def psiSec {n : ℕ} (J : Fin n → ℕ) (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1))) (S : RigidSubset (Fin (n + 1)) 0)
    (hWY : IsWeakHausdorff (YP (B.RR hG) n (gradeOf J))) (hWM : IsWeakHausdorff (MP (B.RR hG) n (gradeOf J))) :
    sdiag.obj (FR hC hpt (gradeOf J) S).internalNerve ⟶
      (realActS B hG J hV hpt S hWY hWM).actionCat.singNerve :=
  (secIso hC hpt (gradeOf J) hV S).hom ≫
    @inv _ _ _ _ (realRigidK B hG J hV hpt S hWY hWM).singNerveMap (isIso_realRigidK_nerve B hG J hV hpt S hWY hWM)

variable {m n : ℕ} (I : Fin m → ℕ) (d : StableAdams.AlgebraicPermutativeCategories.PtMap m n)
  (hVm : ∀ (f : {t : Fin (m + 1) // t ≠ 0} → ℕ) (T : HigherSubsets m),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
  (hVn : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
  (hWYm : IsWeakHausdorff (YP (B.RR hG) m (gradeOf I))) (hWMm : IsWeakHausdorff (MP (B.RR hG) m (gradeOf I)))
  (hWYn : IsWeakHausdorff (YP (B.RR hG) n (gradeOf (imgGrading I d))))
  (hWMn : IsWeakHausdorff (MP (B.RR hG) n (gradeOf (imgGrading I d))))
  (h0 : ∀ x : (B.RR hG).X 0, x = (B.RR hG).pt 0)

include h0 in
/-- **The May side of the bridge intertwines the forward rigid lift with `realFdS`.** -/
theorem psiSec_fdS (U : Finset (Fin m)) :
    sdiag.map (reindexFwdK (toFixedSmash hC hpt) (extGrade (gradeOf I)) (ptLift d) 0 (up U)).nerveMap ≫
        sdiag.map (frCastF hC hpt (extGrade_pushRank (ptLift d) (gradeOf I)).symm (imageR (ptLift d) (gradeOf I) (up U))).nerveMap ≫
          sdiag.map (frCast2 hC hpt (gradeOf_imgGrading I d).symm (up_dI I d U).symm).nerveMap ≫
            psiSec B hG hC hpt (imgGrading I d) hVn (up (dI I d U)) hWYn hWMn =
      psiSec B hG hC hpt I hVm (up U) hWYm hWMm ≫ (realFdS B hG I d hVm hVn hpt hWYm hWMm hWYn hWMn U).singNerveMap := by
  have hI1 := isIso_realRigidK_nerve B hG I hVm hpt (up U) hWYm hWMm
  have hI2 := isIso_realRigidK_nerve B hG (imgGrading I d) hVn hpt (up (dI I d U)) hWYn hWMn
  have C := singNerve_realRigidK_fdS B hG I d hVm hVn hpt hWYm hWMm hWYn hWMn h0 U
  have A := congrArg sdiag.map (nerveIso_reindex hC hpt h0 (ptLift d) (gradeOf I) (up U) hVm hVn)
  have Bq := congrArg sdiag.map (frCast2_nerveIso hC hpt hVn (gradeOf_imgGrading I d).symm (up_dI I d U).symm)
  simp only [Functor.map_comp] at A Bq
  have hX := (congrArg (fun z => sdiag.map (reindexFwdK (toFixedSmash hC hpt) (extGrade (gradeOf I)) (ptLift d) 0
      (up U)).nerveMap ≫ sdiag.map (frCastF hC hpt (extGrade_pushRank (ptLift d) (gradeOf I)).symm
        (imageR (ptLift d) (gradeOf I) (up U))).nerveMap ≫ z) Bq).trans
    ((reassoc_of% A) (sdiag.map (rmCast (B.RR hG) n (gradeOf_imgGrading I d).symm (up_dI I d U).symm).nerveMap))
  have hD := (@IsIso.eq_inv_comp _ _ _ _ _ (realRigidK B hG I hVm hpt (up U) hWYm hWMm).singNerveMap hI1 _ _).2
    (((reassoc_of% C) (@inv _ _ _ _ (realRigidK B hG (imgGrading I d) hVn hpt (up (dI I d U)) hWYn hWMn).singNerveMap hI2)).symm.trans
      ((congrArg ((realFdS B hG I d hVm hVn hpt hWYm hWMm hWYn hWMn U).singNerveMap ≫ ·)
        (@IsIso.hom_inv_id _ _ _ _ _ hI2)).trans (Category.comp_id _)))
  exact ((reassoc_of% hX) (@inv _ _ _ _ (realRigidK B hG (imgGrading I d) hVn hpt (up (dI I d U)) hWYn hWMn).singNerveMap hI2)).trans
    (congrArg (sdiag.map (nerveIso hC hpt (gradeOf I) hVm (up U)).hom ≫ ·) hD)

end StableAdams.ArithmeticFractureSquare.Coherent
