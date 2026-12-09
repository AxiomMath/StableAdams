module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.BaseSideFunctors
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.LabelBlockSum
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.MayLabel
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.RigidBundleConjugation
import Mathlib.Tactic.Polynomial.Basic
import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.NormalizerFold
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.ComparisonCoordinate
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.SigmaFiberEq
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.GLLabel
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `GL^J` labels of the two sides of HB, coordinatewise

* `pre_eq_gPre`: the fibre `(toPtMap d).pre {v}` is `gPre (ptD d) v`;
* `sig_mul`, `sig_inv` (generic): products and inverses in `Σ k, MatrixUnits k`;
* `catCastR_lab`, `catCastJ_lab` (generic): the category casts transport labels along the grading identifications;
* **`lab_mayG`**: the `v`-th `GL^J` label of `mayG` is `glG` of the `v`-th label of the realized May map `fdJ`;
* **`lab_rigG`**: the `v`-th `GL^J` label of `rigG` is the ordered block sum `blockL` of the fibre labels.
-/

open CategoryTheory MonoidalCategory Simplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification.GradedTPC
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop StableAdams.ArithmeticFractureSquare.FdCoord
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.AlgebraicPermutativeCategories.BlockPres

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

theorem sig_mul {a b : ℕ} {x y : MatrixUnits a} {x' y' : MatrixUnits b}
    (hx : (⟨a, x⟩ : Σ k, MatrixUnits k) = ⟨b, x'⟩) (hy : (⟨a, y⟩ : Σ k, MatrixUnits k) = ⟨b, y'⟩) :
    (⟨a, x * y⟩ : Σ k, MatrixUnits k) = ⟨b, x' * y'⟩ := by
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 hx
  obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 hy
  cases eq_of_heq h1; cases eq_of_heq h2; rfl

variable {m n : ℕ}

theorem pre_eq_gPre (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (v : Fin n) :
    (toPtMap d).pre {v} = gPre (ptD d.toFun) v := by
  ext t
  rw [StableAdams.AlgebraicPermutativeCategories.PtMap.mem_pre, mem_gPre]
  constructor
  · rintro ⟨x, hx, h⟩; rw [Finset.mem_singleton.1 hx] at h; exact h
  · intro h; exact ⟨v, Finset.mem_singleton_self v, h⟩

/-- The rigid-category cast transports labels coordinatewise. -/
theorem catCastR_lab {J J' : Fin n → ℕ} {A A' : Finset (Fin n)} (hJ : J = J') (hA : A = A')
    (p : (rigidGL n J A).actionCat.Mor) (v : Fin n) :
    (⟨J' v, (lab _ ((catCast (congrArg₂ (fun J A => (rigidGL n J A).actionCat) hJ hA)).morMap p)).1 v⟩ :
        Σ k, MatrixUnits k) = ⟨J v, (lab _ p).1 v⟩ := by
  subst hJ hA; rfl

/-- The realized-category cast transports labels slotwise. -/
theorem catCastJ_lab {J J' : Fin n → ℕ} {U U' : Finset (Fin n)} (hJ : J = J') (hU : U = U')
    (p : (StableAdams.ArithmeticFractureSquare.ModP.Et.actJ J U).actionCat.Mor) (v : Fin n) :
    (⟨gradeOf J' (eSucc n v), glG _ ((show ∀ s, PD.G (gradeOf J' s) from (show _ × _ from
      (show _ × MJ dglBlock dglGroupConds J' from
        (catCast (congrArg₂ (fun J U => (StableAdams.ArithmeticFractureSquare.ModP.Et.actJ J U).actionCat) hJ hU)).morMap p).2).1)
        (eSucc n v))⟩ : Σ k, MatrixUnits k) =
      ⟨gradeOf J (eSucc n v), glG _ ((show ∀ s, PD.G (gradeOf J s) from (show _ × _ from
        (show _ × MJ dglBlock dglGroupConds J from p).2).1) (eSucc n v))⟩ := by
  subst hJ hU; rfl

variable (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m)

set_option maxHeartbeats 4000000 in
/-- **The `v`-th `GL^J` label of `mayG`** is `glG` of the `v`-th label of the realized May map. -/
theorem lab_mayG (f : (actDR I (zeroRS m)).actionCat.Mor) (v : Fin n) :
    (⟨gamI (ptD d.toFun) (rJ I) v, (lab _ ((mayG d I).morMap f)).1 v⟩ : Σ k, MatrixUnits k) =
      ⟨gradeOf (imgGrading (vecI I) (toPtMap d)) (eSucc n v), glG _ ((show ∀ s, PD.G (gradeOf (imgGrading (vecI I)
        (toPtMap d)) s) from (show _ × _ from (show _ × MJ dglBlock dglGroupConds (imgGrading (vecI I) (toPtMap d)) from
          (StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ (vecI I) (toPtMap d) (nz (zeroRS m).carrier)).morMap f).2).1) (eSucc n v))⟩ :=
  (catCastR_lab (gamI_eq d I).symm (Sv_image_zero d I) _ v).trans
    (catCastJ_lab (vecI_push d I) (nz_imageRS d I (zeroRS m)) _ v)

set_option maxHeartbeats 4000000 in
/-- **The `v`-th `GL^J` label of `rigG`** is the ordered block sum of the fibre labels. -/
theorem lab_rigG (f : (actDR I (zeroRS m)).actionCat.Mor) (v : Fin n) :
    (⟨gamI (ptD d.toFun) (rJ I) v, (lab _ ((rigG d I).morMap f)).1 v⟩ : Σ k, MatrixUnits k) =
      ⟨GradedPermCat.lr (rJ I) (sl (gPre (ptD d.toFun) v)),
        blockL (rJ I) (fun u => (labD I (zeroRS m) (show _ × MPD I from f).2) u) (sl (gPre (ptD d.toFun) v))⟩ := by
  rw [rigG_lab_fst]
  exact blockIt_sl (rJ I) (fun u => (labD I (zeroRS m) (show _ × MPD I from f).2) u) (gPre (ptD d.toFun) v)

theorem eA (v : Fin n) :
    GradedPermCat.lr (vecI I) (sl ((toPtMap d).pre {v})) = gamI (ptD d.toFun) (rJ I) v := by
  rw [pre_eq_gPre]
  exact (congrArg Sigma.fst (blockIt_sl (rJ I) (fun _ => 1) (gPre (ptD d.toFun) v))).symm

/-- **The `GL^J` conjugator of HB**: on a target coordinate with a fibre of at least two points, the inverse of the
realized comparison coordinate of the fibre; the identity otherwise. -/
def a1 (c : (actDR I (zeroRS m)).actionCat.Ob) : ∀ v : Fin n, (rigidFam n (gamI (ptD d.toFun) (rJ I)) ∅).G v :=
  fun v => if h : 2 ≤ ((toPtMap d).pre {v}).card then
    castMU (eA d I v) ((glG _ (ccA (vecI I) dglBlock dglGroupConds
      (show OIS0 dglBlock dglGroupConds (vecI I) (up (nz (zeroRS m).carrier)) from c).1 ⟨_, h⟩))⁻¹)
  else 1

theorem continuous_a1 : Continuous (a1 d I) := continuous_pi fun v => by
  unfold a1
  by_cases h : 2 ≤ ((toPtMap d).pre {v}).card
  · simp only [h, ↓reduceDIte]
    exact (continuous_castMU _).comp (((continuous_glG _).comp ((continuous_ccA (vecI I) dglBlock dglGroupConds
      ⟨(toPtMap d).pre {v}, h⟩).comp (continuous_subtype_val.comp continuous_kspace_val))).inv)
  · simp only [h, ↓reduceDIte]
    exact continuous_const

set_option maxHeartbeats 8000000 in
/-- **The label condition of HB at a target coordinate with a fibre of at least two points.** -/
theorem lab_cond_big (f : (actDR I (zeroRS m)).actionCat.Mor) (v : Fin n) (hA : 2 ≤ ((toPtMap d).pre {v}).card) :
    (lab _ ((mayG d I).morMap f)).1 v * a1 d I ((actDR I (zeroRS m)).actionCat.tgt f) v =
      a1 d I ((actDR I (zeroRS m)).actionCat.src f) v * (lab _ ((rigG d I).morMap f)).1 v := by
  set y0 := (show OIS0 dglBlock dglGroupConds (vecI I) (up (nz (zeroRS m).carrier)) from
    (show OIQS dglBlock dglGroupConds (vecI I) (up (nz (zeroRS m).carrier)) × MJ dglBlock dglGroupConds (vecI I)
      from f).1).1 with hy0
  set g0 := (show OIQS dglBlock dglGroupConds (vecI I) (up (nz (zeroRS m).carrier)) × MJ dglBlock dglGroupConds (vecI I)
      from f).2 with hg0
  have hF := (lab_mayG d I f v).trans ((congrArg (Sigma.mk _)
    (glG_fdD_big (vecI I) (toPtMap d) (nz (zeroRS m).carrier) f v hA)).trans (castMU_sig _ _))
  have hct : actQ dglBlock dglGroupConds y0 (kiPt (vecI I) ((ptLabHomeo dglBlock dglGroupConds (vecI I)).symm g0)) =
      (show OIS0 dglBlock dglGroupConds (vecI I) (up (nz (zeroRS m).carrier)) from
        (actDR I (zeroRS m)).actionCat.tgt f).1 :=
    ((actS_val dglBlock dglGroupConds (vecI I) _ _ _ _).trans (actM_ptLab dglBlock dglGroupConds (vecI I) _ _)).symm
  rw [hct] at hF
  have hat : (⟨gamI (ptD d.toFun) (rJ I) v, a1 d I ((actDR I (zeroRS m)).actionCat.tgt f) v⟩ : Σ k, MatrixUnits k) =
      ⟨_, (glG _ (ccA (vecI I) dglBlock dglGroupConds (show OIS0 dglBlock dglGroupConds (vecI I)
        (up (nz (zeroRS m).carrier)) from (actDR I (zeroRS m)).actionCat.tgt f).1 ⟨_, hA⟩))⁻¹⟩ := by
    simp only [a1, hA, ↓reduceDIte]
    exact castMU_sig _ _
  have has : (⟨gamI (ptD d.toFun) (rJ I) v, a1 d I ((actDR I (zeroRS m)).actionCat.src f) v⟩ : Σ k, MatrixUnits k) =
      ⟨_, (glG _ (ccA (vecI I) dglBlock dglGroupConds y0 ⟨_, hA⟩))⁻¹⟩ := by
    simp only [a1, hA, ↓reduceDIte]
    exact castMU_sig _ _
  have hG := lab_rigG d I f v
  rw [← pre_eq_gPre] at hG
  have hB : blockL (rJ I) (fun u => (labD I (zeroRS m) (show _ × MPD I from f).2) u) (sl ((toPtMap d).pre {v})) =
      blockL (vecI I) (fun u => glG (vecI I u) ((kiPt (vecI I) ((ptLabHomeo dglBlock dglGroupConds (vecI I)).symm g0)).1 u))
        (sl ((toPtMap d).pre {v})) := by
    congr 1
    funext u
    rw [← ptLab_fst_slot, Homeomorph.apply_symm_apply]
    rfl
  rw [hB] at hG
  refine sigma_val_eq (sig_mul hF hat) ((sig_mul has hG).trans ?_)
  rw [mul_inv_cancel_right]

set_option maxHeartbeats 8000000 in
/-- **The label condition of HB at a target coordinate with at most one preimage**: the labels agree on the nose. -/
theorem lab_cond_small (f : (actDR I (zeroRS m)).actionCat.Mor) (v : Fin n) (hA : ¬ 2 ≤ ((toPtMap d).pre {v}).card) :
    (lab _ ((mayG d I).morMap f)).1 v * a1 d I ((actDR I (zeroRS m)).actionCat.tgt f) v =
      a1 d I ((actDR I (zeroRS m)).actionCat.src f) v * (lab _ ((rigG d I).morMap f)).1 v := by
  simp only [a1, hA, ↓reduceDIte, mul_one, one_mul]
  rcases card_lt_two hA with h0 | ⟨u, hu⟩
  · have : Subsingleton ((rigidFam n (gamI (ptD d.toFun) (rJ I)) ∅).G v) := by
      change Subsingleton (MatrixUnits _)
      rw [← eA d I v, h0, sl_empty]
      exact ⟨fun x y => Units.ext (funext fun i => i.elim0)⟩
    exact Subsingleton.elim _ _
  · have hF := (lab_mayG d I f v).trans ((congrArg (Sigma.mk _)
      (glG_fdD (vecI I) (toPtMap d) (nz (zeroRS m).carrier) f v u hu)).trans (castMU_sig _ _))
    have hG := lab_rigG d I f v
    rw [← pre_eq_gPre, hu, sl_singleton] at hG
    refine sigma_val_eq hF (hG.trans ?_)
    exact congrArg (Sigma.mk _) (blockUnits_zero_right _ _)

/-- **The GL⁺ reset of HB**: the continuous natural transformation `mayG ⇒ rigG`. -/
def tauB : ContArrowFunctor.ContNatTrans (mayG d I) (rigG d I) :=
  resetNat (mayG d I) (rigG d I) (a1 d I) (continuous_a1 d I) (rigG_ob_plus d I) (rigG_lab_plus d I)
    (fun f => funext fun v => by
      by_cases h : 2 ≤ ((toPtMap d).pre {v}).card
      · exact lab_cond_big d I f v h
      · exact lab_cond_small d I f v h)

variable {s : Fin (n + 1)} (hs : s ≠ 0)

/-- **The base homotopy HB** of `clause3HC_glDiskRigidSections_of_secCyl`. -/
def HB : (glMayF I).obj (zeroRS m) ⊗ Δ[1] ⟶ (rigData d I hs).ulift.B' := HBof d I hs (tauB d I)

theorem HB_ι₀ : SSet.ι₀ ≫ HB d I hs = (glMayData d I (blockRS d s)).L0 ≫ baseCmp d I hs := HBof_ι₀ d I hs _

theorem HB_ι₁ : SSet.ι₁ ≫ HB d I hs = (mayRigNat I).app (zeroRS m) ≫ (rigData d I hs).ulift.L0 :=
  HBof_ι₁ d I hs _

end StableAdams.SectionedFibrationClassification.FracQ
