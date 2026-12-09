module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.BaseHomotopy
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.SideFunctors
import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.NormalizerFold
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.ComparisonCoordinate
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.SigmaFiberEq
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.GLLabel
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `GL^J` labels of the two sides of HU, and the conjugator of HU

For a pointed `d`, a grade `I`, `s ≠ 0` with nonempty preimage, and the block `T_s`:

* `ccPt_insQ_retrQ`, `ccA_insQ_retrQ` (generic): lowering keeps the realized comparison coordinates;
* `lowU`: realized lowering `T_s → 0` (whose diagonal singular nerve is `fretr`);
* **`a1U = a1 ∘ lowU`**: HB's `GL^J` conjugator read through the lowering, with `a1U_big`: on a fibre of at least
  two points it is the inverse of the realized comparison coordinate of the source object itself;
* `lab_mayU`, `lab_rigU`: the `v`-th labels of `mayU` and `rigU`;
* **`lab_condU`**: `lab mayU(f) · a1U(tgt f) = a1U(src f) · lab rigU(f)` at every target coordinate, every fibre size.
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

section Generic

variable {P : StableAdams.AlgebraicPermutativeCategories.GradedPermCat (Over SpecC)} {k : ℕ} (J : Fin k → ℕ)
  (B : StableAdams.AlgebraicPermutativeCategories.BlockPres P) (hG : StableAdams.AlgebraicPermutativeCategories.GroupConds P)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

/-- Lowering keeps the realized comparison coordinates. -/
theorem ccPt_insQ_retrQ (R : Finset (Fin k)) (y : OIQ P J) :
    ccPt J B hG (insQ J R (retrQ J R y)) = ccPt J B hG y := by
  unfold ccPt
  rw [(oIFiber_insQ_retrQ B hG J R y).1]

theorem ccA_insQ_retrQ (R : Finset (Fin k)) (y : OIQ P J) (A : CompSub k) :
    ccA J B hG (insQ J R (retrQ J R y)) A = ccA J B hG y A := by
  rw [ccA_eq, ccA_eq, ccPt_insQ_retrQ]

end Generic

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) {s : Fin (n + 1)} (hs : s ≠ 0)

/-- realized lowering from the block `T_s` to the zero section. -/
abbrev lowU : ContArrowFunctor (actDR I (blockRS d s)).actionCat (actDR I (zeroRS m)).actionCat :=
  glLower I (zeroRS_le m (blockRS d s))

/-- **The `GL^J` conjugator of HU**: HB's conjugator read through the lowering. -/
def a1U (c : (actDR I (blockRS d s)).actionCat.Ob) :
    ∀ v : Fin n, (rigidFam n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}).G v :=
  a1 d I ((lowU d I).obMap c)

theorem continuous_a1U : Continuous (a1U d I hs) := (continuous_a1 d I).comp (lowU d I).continuous_obMap

theorem a1U_big (c : (actDR I (blockRS d s)).actionCat.Ob) (v : Fin n) (h : 2 ≤ ((toPtMap d).pre {v}).card) :
    a1U d I hs c v = castMU (eA d I v) ((glG _ (ccA (vecI I) dglBlock dglGroupConds
      (show OIS0 dglBlock dglGroupConds (vecI I) (up (nz (blockRS d s).carrier)) from c).1 ⟨_, h⟩))⁻¹) := by
  simp only [a1U, a1, h, ↓reduceDIte]
  exact congrArg (fun z => castMU (eA d I v) ((glG _ z)⁻¹))
    (ccA_insQ_retrQ (vecI I) dglBlock dglGroupConds (nz (zeroRS m).carrier) _ ⟨_, h⟩)

theorem a1U_small (c : (actDR I (blockRS d s)).actionCat.Ob) (v : Fin n) (h : ¬ 2 ≤ ((toPtMap d).pre {v}).card) :
    a1U d I hs c v = 1 := by
  simp only [a1U, a1, h, ↓reduceDIte]
  rfl

variable (hne : ∃ t, t ≠ 0 ∧ d.toFun t = s)

set_option maxHeartbeats 4000000 in
/-- **The `v`-th `GL^J` label of `mayU`** is `glG` of the `v`-th label of the realized May map. -/
theorem lab_mayU (f : (actDR I (blockRS d s)).actionCat.Mor) (v : Fin n) :
    (⟨gamI (ptD d.toFun) (rJ I) v, (lab _ ((mayU d I hs hne).morMap f)).1 v⟩ : Σ k, MatrixUnits k) =
      ⟨gradeOf (imgGrading (vecI I) (toPtMap d)) (eSucc n v), glG _ ((show ∀ s, PD.G (gradeOf (imgGrading (vecI I)
        (toPtMap d)) s) from (show _ × _ from (show _ × MJ dglBlock dglGroupConds (imgGrading (vecI I) (toPtMap d)) from
          (StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ (vecI I) (toPtMap d) (nz (blockRS d s).carrier)).morMap f).2).1) (eSucc n v))⟩ :=
  (catCastR_lab (gamI_eq d I).symm (Sv_image_blockRS d I hs hne) _ v).trans
    (catCastJ_lab (vecI_push d I) (nz_imageRS d I (blockRS d s)) _ v)

theorem rigU_lab_fst (f : (actDR I (blockRS d s)).actionCat.Mor) :
    (lab _ ((rigU d I hs).morMap f)).1 =
      gamGrp (ptD d.toFun) (rJ I) (lab _ ((cmpDHFun I (blockRS d s)).morMap f)).1 := rfl

theorem rigU_ob_plus (c : (actDR I (blockRS d s)).actionCat.Ob) : (show _ × _ from (rigU d I hs).obMap c).2 = 1 := rfl

theorem rigU_lab_plus (f : (actDR I (blockRS d s)).actionCat.Mor) : (lab _ ((rigU d I hs).morMap f)).2 = 1 := rfl

set_option maxHeartbeats 4000000 in
/-- **The `v`-th `GL^J` label of `rigU`** is the ordered block sum of the fibre labels. -/
theorem lab_rigU (f : (actDR I (blockRS d s)).actionCat.Mor) (v : Fin n) :
    (⟨gamI (ptD d.toFun) (rJ I) v, (lab _ ((rigU d I hs).morMap f)).1 v⟩ : Σ k, MatrixUnits k) =
      ⟨GradedPermCat.lr (rJ I) (sl (gPre (ptD d.toFun) v)),
        blockL (rJ I) (fun u => (labD I (blockRS d s) (show _ × MPD I from f).2) u) (sl (gPre (ptD d.toFun) v))⟩ := by
  rw [rigU_lab_fst]
  exact blockIt_sl (rJ I) (fun u => (labD I (blockRS d s) (show _ × MPD I from f).2) u) (gPre (ptD d.toFun) v)

set_option maxHeartbeats 8000000 in
/-- **The label condition of HU at a target coordinate with a fibre of at least two points.** -/
theorem lab_condU_big (f : (actDR I (blockRS d s)).actionCat.Mor) (v : Fin n) (hA : 2 ≤ ((toPtMap d).pre {v}).card) :
    (lab _ ((mayU d I hs hne).morMap f)).1 v * a1U d I hs ((actDR I (blockRS d s)).actionCat.tgt f) v =
      a1U d I hs ((actDR I (blockRS d s)).actionCat.src f) v * (lab _ ((rigU d I hs).morMap f)).1 v := by
  set y0 := (show OIS0 dglBlock dglGroupConds (vecI I) (up (nz (blockRS d s).carrier)) from
    (show OIQS dglBlock dglGroupConds (vecI I) (up (nz (blockRS d s).carrier)) × MJ dglBlock dglGroupConds (vecI I)
      from f).1).1 with hy0
  set g0 := (show OIQS dglBlock dglGroupConds (vecI I) (up (nz (blockRS d s).carrier)) × MJ dglBlock dglGroupConds (vecI I)
      from f).2 with hg0
  have hF := (lab_mayU d I hs hne f v).trans ((congrArg (Sigma.mk _)
    (glG_fdD_big (vecI I) (toPtMap d) (nz (blockRS d s).carrier) f v hA)).trans (castMU_sig _ _))
  have hct : actQ dglBlock dglGroupConds y0 (kiPt (vecI I) ((ptLabHomeo dglBlock dglGroupConds (vecI I)).symm g0)) =
      (show OIS0 dglBlock dglGroupConds (vecI I) (up (nz (blockRS d s).carrier)) from
        (actDR I (blockRS d s)).actionCat.tgt f).1 :=
    ((actS_val dglBlock dglGroupConds (vecI I) _ _ _ _).trans (actM_ptLab dglBlock dglGroupConds (vecI I) _ _)).symm
  rw [hct] at hF
  have hat : (⟨gamI (ptD d.toFun) (rJ I) v, a1U d I hs ((actDR I (blockRS d s)).actionCat.tgt f) v⟩ :
      Σ k, MatrixUnits k) =
      ⟨_, (glG _ (ccA (vecI I) dglBlock dglGroupConds (show OIS0 dglBlock dglGroupConds (vecI I)
        (up (nz (blockRS d s).carrier)) from (actDR I (blockRS d s)).actionCat.tgt f).1 ⟨_, hA⟩))⁻¹⟩ := by
    rw [a1U_big d I hs _ v hA]
    exact castMU_sig _ _
  have has : (⟨gamI (ptD d.toFun) (rJ I) v, a1U d I hs ((actDR I (blockRS d s)).actionCat.src f) v⟩ :
      Σ k, MatrixUnits k) = ⟨_, (glG _ (ccA (vecI I) dglBlock dglGroupConds y0 ⟨_, hA⟩))⁻¹⟩ := by
    rw [a1U_big d I hs _ v hA]
    exact castMU_sig _ _
  have hG := lab_rigU d I hs f v
  rw [← pre_eq_gPre] at hG
  have hB : blockL (rJ I) (fun u => (labD I (blockRS d s) (show _ × MPD I from f).2) u)
      (sl ((toPtMap d).pre {v})) =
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
/-- **The label condition of HU at a target coordinate with at most one preimage**: the labels agree. -/
theorem lab_condU_small (f : (actDR I (blockRS d s)).actionCat.Mor) (v : Fin n)
    (hA : ¬ 2 ≤ ((toPtMap d).pre {v}).card) :
    (lab _ ((mayU d I hs hne).morMap f)).1 v * a1U d I hs ((actDR I (blockRS d s)).actionCat.tgt f) v =
      a1U d I hs ((actDR I (blockRS d s)).actionCat.src f) v * (lab _ ((rigU d I hs).morMap f)).1 v := by
  rw [a1U_small d I hs _ v hA, a1U_small d I hs _ v hA, mul_one, one_mul]
  rcases card_lt_two hA with h0 | ⟨u, hu⟩
  · have : Subsingleton ((rigidFam n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}).G v) := by
      change Subsingleton (MatrixUnits _)
      rw [← eA d I v, h0, sl_empty]
      exact ⟨fun x y => Units.ext (funext fun i => i.elim0)⟩
    exact Subsingleton.elim _ _
  · have hF := (lab_mayU d I hs hne f v).trans ((congrArg (Sigma.mk _)
      (glG_fdD (vecI I) (toPtMap d) (nz (blockRS d s).carrier) f v u hu)).trans (castMU_sig _ _))
    have hG := lab_rigU d I hs f v
    rw [← pre_eq_gPre, hu, sl_singleton] at hG
    refine sigma_val_eq hF (hG.trans ?_)
    exact congrArg (Sigma.mk _) (blockUnits_zero_right _ _)

theorem lab_condU (f : (actDR I (blockRS d s)).actionCat.Mor) :
    (lab _ ((mayU d I hs hne).morMap f)).1 * a1U d I hs ((actDR I (blockRS d s)).actionCat.tgt f) =
      a1U d I hs ((actDR I (blockRS d s)).actionCat.src f) * (lab _ ((rigU d I hs).morMap f)).1 :=
  funext fun v => by
    by_cases h : 2 ≤ ((toPtMap d).pre {v}).card
    · exact lab_condU_big d I hs hne f v h
    · exact lab_condU_small d I hs hne f v h

end StableAdams.SectionedFibrationClassification.FracQ
