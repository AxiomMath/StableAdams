module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.MaySectionMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.ForwardRigidMaps
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.NaturalityLowering
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.CoordinateReset
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the May side of the bridges in the support

* `cRetrF_self`, **`resetMayF_self`**: the Graded coordinate reset to the same support is the identity
  (`cRetrF`, `resetX_of_rigidY`, `obHomeo`, `morHomeo`);
* `up_subset`;
* **`psiSec_lower`**, **`psiSec_raise`**: `psiSec` intertwines the forward rigid maps of retractions and
  inclusions with the realized lowering and raising functors (`nerveIso_rigMap`, `realRigidK_comp_lower`,
  `realRigidK_comp_raise`).
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Opposite Topology
  StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.SectionedFibrationClassification.InversePair

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

section Reset

variable {n : ℕ} (I : JJ n → ℕ) (Q : GradedTPC.{0})
  (hV : ∀ (f : JJ n → ℕ) (T : HigherSubsets n), ValueUnitInversion (Q.G (gradeSum (extGrade f) T.1)))
  (hpt : PointedLabels Q) (hWY : IsWeakHausdorff (YP Q n I)) (hWM : IsWeakHausdorff (MP Q n I))

/-- The coordinate retraction onto the same support is the identity. -/
theorem cRetrF_self (S : RigidSubset (Fin (n + 1)) 0) :
    cRetrF n I Q hpt hWY hWM S S = ContArrowFunctor.id _ := by
  refine fext (fun y => ?_) (fun f => ?_)
  · apply Subtype.ext
    refine Prod.ext (funext fun t => ?_) rfl
    change (if t.1 ∈ S.carrier then _ else Q.pt (I t)) = _
    split_ifs with ht
    · rfl
    · exact ((show {y // RigidY Q n I S y} from y).2 t ht).symm
  · refine Prod.ext (Subtype.ext (Prod.ext (funext fun t => ?_) rfl)) rfl
    change (if t.1 ∈ S.carrier then _ else Q.pt (I t)) = _
    split_ifs with ht
    · rfl
    · exact ((show {y // RigidY Q n I S y} from (show YS Q n I S × MP Q n I from f).1).2 t ht).symm

/-- **The Graded reset to the same support is the identity.** -/
theorem resetMayF_self (S : RigidSubset (Fin (n + 1)) 0) :
    resetMayF Q I hV hpt hWY hWM S S = ContArrowFunctor.id _ := by
  unfold resetMayF
  rw [cRetrF_self]
  exact fext (fun a => (obHomeo hV).symm_apply_apply a) (fun f => (morHomeo hV hpt).symm_apply_apply f)

end Reset

theorem up_subset {n : ℕ} {R R' : Finset (Fin n)} (h : R ⊆ R') : (up R).carrier ⊆ (up R').carrier :=
  Finset.insert_subset_insert _ (Finset.map_subset_map.2 h)

variable {P : GradedPermCat (Over SpecC)} [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] (B : BlockPres P) (hG : GroupConds P)
  (hC : (B.RR hG).ConstantSymmetry) (hpt : PointedLabels (B.RR hG)) {n : ℕ} (J : Fin n → ℕ)
  (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
  (hWY : IsWeakHausdorff (YP (B.RR hG) n (gradeOf J))) (hWM : IsWeakHausdorff (MP (B.RR hG) n (gradeOf J)))

/-- **`psiSec` is natural for rigid retractions.** -/
theorem psiSec_lower {R R' : Finset (Fin n)} (h : R ⊆ R') :
    sdiag.map (rigMap (toFixedSmash hC hpt) (extGrade (gradeOf J)) (retr (up_subset h))).nerveMap ≫
        psiSec B hG hC hpt J hV (up R) hWY hWM =
      psiSec B hG hC hpt J hV (up R') hWY hWM ≫ (realLower B hG J hV hpt hWY hWM R R').singNerveMap := by
  have hI1 := isIso_realRigidK_nerve B hG J hV hpt (up R) hWY hWM
  have hI2 := isIso_realRigidK_nerve B hG J hV hpt (up R') hWY hWM
  have A := congrArg sdiag.map (nerveIso_rigMap hC hpt (gradeOf J) hV hWY hWM (retr (up_subset h)))
  simp only [Functor.map_comp] at A
  have hGm : (resetMayG hpt (gradeOf J) hV hWY hWM (retr (up_subset h))).singNerveMap =
      (resetMayF (B.RR hG) (gradeOf J) hV hpt hWY hWM (up R') (up R)).singNerveMap := by
    show ((resetMayF (B.RR hG) (gradeOf J) hV hpt hWY hWM (up R') (up R)).comp
      (resetMayF (B.RR hG) (gradeOf J) hV hpt hWY hWM (up R) (up R))).singNerveMap = _
    rw [resetMayF_self]
    rfl
  have hL := congrArg ContArrowFunctor.singNerveMap (realRigidK_comp_lower B hG J hV hpt hWY hWM R R')
  rw [ContArrowFunctor.singNerveMap_comp, ContArrowFunctor.singNerveMap_comp] at hL
  have hD := (@IsIso.eq_inv_comp _ _ _ _ _ (realRigidK B hG J hV hpt (up R') hWY hWM).singNerveMap hI2 _ _).2
    (((reassoc_of% hL) (@inv _ _ _ _ (realRigidK B hG J hV hpt (up R) hWY hWM).singNerveMap hI1)).symm.trans
      ((congrArg ((realLower B hG J hV hpt hWY hWM R R').singNerveMap ≫ ·)
        (@IsIso.hom_inv_id _ _ _ _ _ hI1)).trans (Category.comp_id _)))
  exact ((reassoc_of% A) (@inv _ _ _ _ (realRigidK B hG J hV hpt (up R) hWY hWM).singNerveMap hI1)).trans
    (congrArg (sdiag.map (nerveIso hC hpt (gradeOf J) hV (up R')).hom ≫ ·)
      ((congrArg (· ≫ @inv _ _ _ _ (realRigidK B hG J hV hpt (up R) hWY hWM).singNerveMap hI1) hGm).trans hD))

/-- **`psiSec` is natural for rigid inclusions.** -/
theorem psiSec_raise {R R' : Finset (Fin n)} (h : R ⊆ R') :
    sdiag.map (rigMap (toFixedSmash hC hpt) (extGrade (gradeOf J)) (incl (up_subset h))).nerveMap ≫
        psiSec B hG hC hpt J hV (up R') hWY hWM =
      psiSec B hG hC hpt J hV (up R) hWY hWM ≫ (realRaise B hG J hV hpt hWY hWM h).singNerveMap := by
  have hI1 := isIso_realRigidK_nerve B hG J hV hpt (up R) hWY hWM
  have hI2 := isIso_realRigidK_nerve B hG J hV hpt (up R') hWY hWM
  have A := congrArg sdiag.map (nerveIso_rigMap hC hpt (gradeOf J) hV hWY hWM (incl (up_subset h)))
  simp only [Functor.map_comp] at A
  have hGm : (resetMayG hpt (gradeOf J) hV hWY hWM (incl (up_subset h))).singNerveMap =
      (resetMayF (B.RR hG) (gradeOf J) hV hpt hWY hWM (up R) (up R')).singNerveMap := by
    show ((resetMayF (B.RR hG) (gradeOf J) hV hpt hWY hWM (up R) (up R)).comp
      (resetMayF (B.RR hG) (gradeOf J) hV hpt hWY hWM (up R) (up R'))).singNerveMap = _
    rw [resetMayF_self]
    rfl
  have hL := congrArg ContArrowFunctor.singNerveMap (realRigidK_comp_raise B hG J hV hpt hWY hWM h)
  rw [ContArrowFunctor.singNerveMap_comp, ContArrowFunctor.singNerveMap_comp] at hL
  have hD := (@IsIso.eq_inv_comp _ _ _ _ _ (realRigidK B hG J hV hpt (up R) hWY hWM).singNerveMap hI1 _ _).2
    (((reassoc_of% hL) (@inv _ _ _ _ (realRigidK B hG J hV hpt (up R') hWY hWM).singNerveMap hI2)).symm.trans
      ((congrArg ((realRaise B hG J hV hpt hWY hWM h).singNerveMap ≫ ·)
        (@IsIso.hom_inv_id _ _ _ _ _ hI2)).trans (Category.comp_id _)))
  exact ((reassoc_of% A) (@inv _ _ _ _ (realRigidK B hG J hV hpt (up R') hWY hWM).singNerveMap hI2)).trans
    (congrArg (sdiag.map (nerveIso hC hpt (gradeOf J) hV (up R)).hom ≫ ·)
      ((congrArg (· ≫ @inv _ _ _ _ (realRigidK B hG J hV hpt (up R') hWY hWM).singNerveMap hI2) hGm).trans hD))

end StableAdams.ArithmeticFractureSquare.Coherent
