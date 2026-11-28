module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.RealizedProjection
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.InsideSupport
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.NaturalityLowering
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLRigidRetraction
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.OutsideSupport
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.PolarDeformationRetraction StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset

/-!
# The realized Segal projections commute with the realized lowering

For the Segal projection `d_s` and a support `R ∌ s` (in particular the zero section):

* `isEmpty_higher_one`: a one-element grading has no higher coordinates;
* `lowerJ`: realized lowering at an arbitrary grading; `castCAF_lowerJ` (generic): the grading transport
  commutes with it;
* `fdJ_lower_obj`, `jj_one_eq`, `hdS_lower`, **`fdJ_lower`**: `lower ; realFdS(d_s) = realFdS(d_s) ; lower`, strictly,
  as continuous internal functors (objects: both sphere coordinates are basepoints by rigidity, the image supports
  being empty; labels: both are the `s`-th label of `g`, `kiPt_hdQ_single`);
* **`projMay_lower`**: on singular nerves, `lower_{S → 0} ; projMay_0 = projMay_S ; lower`, the base-face
  commutativity needed for the realized square of clause (2).
-/

noncomputable section
namespace StableAdams.ArithmeticFractureSquare.FdCoord

instance isEmpty_higher_one : IsEmpty (HigherSubsets 1) := ⟨fun T => by
  have h2 := T.2
  have h1 : (T.1.carrier.erase 0).card ≤ ((Finset.univ : Finset (Fin 2)).erase 0).card :=
    Finset.card_le_card (Finset.erase_subset_erase 0 (Finset.subset_univ _))
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
  change 2 ≤ (T.1.carrier.erase 0).card at h2
  omega⟩

/-- realized lowering on the realized `(D, GL)` system, at an arbitrary grading. -/
abbrev lowerJ {k : ℕ} (J : Fin k → ℕ) (R R' : Finset (Fin k)) :=
  realLower dglBlock dglGroupConds J (fun _ _ => realizedDGL_vui _) realizedDGL_pointedLabels
    (whY_realizedDGL k _) (whM_realizedDGL k _) R R'

/-- The grading transport `castCAF` commutes with the realized lowering. -/
theorem castCAF_lowerJ {k : ℕ} {J J' : Fin k → ℕ} (h : J = J') {R₁ R₁' R₂ R₂' : Finset (Fin k)}
    (h₁ : R₁ = R₁') (h₂ : R₂ = R₂') (hA : (actJ J R₂).actionCat = (actJ J' R₂').actionCat)
    (hB : (actJ J R₁).actionCat = (actJ J' R₁').actionCat) :
    (castCAF hA).comp (lowerJ J' R₁' R₂') = (lowerJ J R₁ R₂).comp (castCAF hB) := by
  subst h h₁ h₂
  rfl

variable {n : ℕ} (J : Fin n → ℕ) (s : Fin n) {R : Finset (Fin n)} (R' : Finset (Fin n))

theorem dI_proj_out' (hs : s ∉ R) : dI J (toPtMap (FinPt.proj n s)) R = ∅ := dI_proj_out J s hs

theorem fdJ_lower_obj (hs : s ∉ R) (y : OIQS dglBlock dglGroupConds J (up R')) :
    (fdJ J (toPtMap (FinPt.proj n s)) R).obMap ((lowerJ J R R').obMap y) =
      (lowerJ (imgGrading J (toPtMap (FinPt.proj n s))) (dI J (toPtMap (FinPt.proj n s)) R)
        (dI J (toPtMap (FinPt.proj n s)) R')).obMap ((fdJ J (toPtMap (FinPt.proj n s)) R').obMap y) := by
  have hR := dI_proj_out' J s hs
  apply Subtype.ext
  apply (dglBlock.oIFiber dglGroupConds _).injective
  refine oIFiber_ext dglBlock dglGroupConds _ (fun t' => ?_) (funext fun T => isEmptyElim T)
  have ht : t'.1 ∉ (up (dI J (toPtMap (FinPt.proj n s)) R)).carrier := by
    rw [hR]; intro h; exact t'.2 (by simpa [up] using h)
  exact (insQ_rigid dglBlock dglGroupConds _ _ _ t' ht).trans (insQ_rigid dglBlock dglGroupConds _ _ _ t' ht).symm

theorem jj_one_eq (t' : StableAdams.ConnectiveComplexKTheory.Graded.JJ 1) : t' = slotEquiv 1 0 :=
  Subtype.ext (by
    have h := t'.2
    rcases t' with ⟨v, hv⟩
    fin_cases v
    · exact absurd rfl hv
    · rfl)

theorem hdS_lower (y : OIQS dglBlock dglGroupConds J (up R')) (g : MJ dglBlock dglGroupConds J) :
    hdS dglBlock dglGroupConds J (toPtMap (FinPt.proj n s)) (lowerQS dglBlock dglGroupConds J R y) g =
      hdS dglBlock dglGroupConds J (toPtMap (FinPt.proj n s)) y g := by
  rw [hdS_eq, hdS_eq]
  refine Prod.ext (funext fun t' => ?_) (funext fun T => isEmptyElim T)
  obtain rfl := jj_one_eq t'
  change (show ∀ w, PD.G (gradeOf (imgGrading J (toPtMap (FinPt.proj n s))) w) from
      (show _ × _ from ptLabHomeo dglBlock dglGroupConds _ _).1) (slotEquiv 1 0) =
    (show ∀ w, PD.G (gradeOf (imgGrading J (toPtMap (FinPt.proj n s))) w) from
      (show _ × _ from ptLabHomeo dglBlock dglGroupConds _ _).1) (slotEquiv 1 0)
  rw [ptLab_fst_slot, ptLab_fst_slot, kiPt_hdQ_single dglBlock J _ 0 s (pre_proj s),
    kiPt_hdQ_single dglBlock J _ 0 s (pre_proj s)]

set_option maxHeartbeats 4000000 in
/-- **realized Segal projection commutes with the realized lowering** onto a support not containing `s`:
`lower ; realFdS(d_s) = realFdS(d_s) ; lower`, strictly, as continuous internal functors. -/
theorem fdJ_lower (hs : s ∉ R) :
    (lowerJ J R R').comp (fdJ J (toPtMap (FinPt.proj n s)) R) =
      (fdJ J (toPtMap (FinPt.proj n s)) R').comp
        (lowerJ (imgGrading J (toPtMap (FinPt.proj n s))) (dI J (toPtMap (FinPt.proj n s)) R)
          (dI J (toPtMap (FinPt.proj n s)) R')) := by
  have hobj : ∀ y, ((lowerJ J R R').comp (fdJ J (toPtMap (FinPt.proj n s)) R)).obMap y =
      ((fdJ J (toPtMap (FinPt.proj n s)) R').comp
        (lowerJ (imgGrading J (toPtMap (FinPt.proj n s))) (dI J (toPtMap (FinPt.proj n s)) R)
          (dI J (toPtMap (FinPt.proj n s)) R'))).obMap y := fun y => fdJ_lower_obj J s R' hs y
  refine caf_ext (funext hobj) (funext fun q => Prod.ext ?_ ?_)
  · exact (ContArrowFunctor.src_morMap _ q).trans ((hobj _).trans (ContArrowFunctor.src_morMap _ q).symm)
  · exact hdS_lower J s R' _ _

theorem not_mem_nz_zero {n : ℕ} (s : Fin n) : s ∉ nz (zeroRS n).carrier := by
  simp [nz, zeroRS, Fin.succ_ne_zero]

set_option maxHeartbeats 4000000 in
/-- **The realized Segal projection commutes with the realized lowering to the zero section**, on singular nerves:
`lower_{S → 0} ; projMay_0 = projMay_S ; lower_{d_s S → d_s 0}`. -/
theorem projMay_lower {n : ℕ} (I : Vec n) (U : RS n) (s : Fin n) :
    (lowerJ (vecI I) (nz (zeroRS n).carrier) (nz U.carrier)).singNerveMap ≫ projMay I (zeroRS n) s =
      projMay I U s ≫ (lowerJ (vecI (MonoidGamma.push (FinPt.proj n s) I))
        (nz (imageRS (FinPt.proj n s) I (zeroRS n)).carrier) (nz (imageRS (FinPt.proj n s) I U).carrier)).singNerveMap := by
  unfold projMay
  rw [← singNerveMap_castCAF (actJ_proj_eq I (zeroRS n) s), ← singNerveMap_castCAF (actJ_proj_eq I U s),
    ← ContArrowFunctor.singNerveMap_comp, ← ContArrowFunctor.singNerveMap_comp, ← ContArrowFunctor.singNerveMap_comp,
    ← ContArrowFunctor.singNerveMap_comp]
  congr 1
  have e1 := fdJ_lower (vecI I) s (nz U.carrier) (not_mem_nz_zero s)
  have e2 := castCAF_lowerJ (img_proj I s) (dI_proj_eq I (zeroRS n) s) (dI_proj_eq I U s) (actJ_proj_eq I U s)
    (actJ_proj_eq I (zeroRS n) s)
  calc ((lowerJ (vecI I) (nz (zeroRS n).carrier) (nz U.carrier)).comp
        (fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz (zeroRS n).carrier))).comp (castCAF (actJ_proj_eq I (zeroRS n) s))
      = ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).comp
          (lowerJ _ _ _)).comp (castCAF (actJ_proj_eq I (zeroRS n) s)) := by rw [e1]
    _ = (fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).comp
          ((castCAF (actJ_proj_eq I U s)).comp (lowerJ _ _ _)) := by rw [e2]; rfl

end StableAdams.ArithmeticFractureSquare.FdCoord
