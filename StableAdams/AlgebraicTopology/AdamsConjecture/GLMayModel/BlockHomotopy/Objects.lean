module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.Labels
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.ConjugateFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.MovingFunctor
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.SigmaFiberEq
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The objects of the two sides of HU, and the realized endpoint as a conjugate of `G_0`

For a pointed `d`, a grade `I`, `s ≠ 0` with nonempty preimage `A = d⁻¹{s-1}`, and the block `T_s`:

* Σ-level transport (generic): `sigS_castSph`, `sigX_cast`, `sig_sphD`, `sig_sphAct`, `sig_rkWR`, `sig_one`;
  `ofFn_blkE`: the enumeration of a finite set lists it in sorted order;
* **`mayU_coord`**: the `(s-1)`-coordinate of `mayU(c)` is `sphD (⊗_{u ∈ A} x_u(c)) · glG(c_A(c))`
  (`xR_fdQ`, lowering at the image support, the category casts);
* **`obj_condU`**: `mayU(c) · aU(c) = G_0(c)`, where `aU = (a1U, (mayU(-)^+)⁻¹)`; every other target coordinate is
  rigid, and at `s-1` the comparison coordinate cancels (`a1U_big`) or is trivial (`|A| ≤ 1`);
* **`conjU_zero`**: `conjFun G_0 aU = mayU`.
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

section Sig

theorem sigS_castSph {a b : ℕ} (e : a = b) (x : SphT a) : (⟨b, castSph e x⟩ : Σ k, SphT k) = ⟨a, x⟩ := by
  subst e; rfl

theorem sigX_cast {a b : ℕ} (e : a = b) (x : dglBlock.Xr a) :
    (⟨b, castHomeo dglBlock.Xr e x⟩ : Σ k, dglBlock.Xr k) = ⟨a, x⟩ := by
  subst e; rfl

theorem sig_sphD {a b : ℕ} {x : dglBlock.Xr a} {y : dglBlock.Xr b}
    (h : (⟨a, x⟩ : Σ k, dglBlock.Xr k) = ⟨b, y⟩) : (⟨a, sphD a x⟩ : Σ k, SphT k) = ⟨b, sphD b y⟩ := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  cases eq_of_heq h; rfl

theorem sig_sphAct {a b : ℕ} {x : SphT a} {x' : SphT b} {g : MatrixUnits a} {g' : MatrixUnits b}
    (hx : (⟨a, x⟩ : Σ k, SphT k) = ⟨b, x'⟩) (hg : (⟨a, g⟩ : Σ k, MatrixUnits k) = ⟨b, g'⟩) :
    (⟨a, (sphGL a).act x g⟩ : Σ k, SphT k) = ⟨b, (sphGL b).act x' g'⟩ := by
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 hx
  obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 hg
  cases eq_of_heq h1; cases eq_of_heq h2; rfl

theorem sig_one {a b : ℕ} (e : a = b) : (⟨a, (1 : MatrixUnits a)⟩ : Σ k, MatrixUnits k) = ⟨b, 1⟩ := by
  subst e; rfl

theorem sig_rkWR {m : ℕ} {J J' : Fin m → ℕ} {x : ∀ u, dglBlock.Xr (J u)} {x' : ∀ u, dglBlock.Xr (J' u)}
    (h : ∀ u, (⟨J u, x u⟩ : Σ k, dglBlock.Xr k) = ⟨J' u, x' u⟩) (L : List (Fin m)) :
    (⟨GradedPermCat.lr J L, rkWR J dglBlock x L⟩ : Σ k, dglBlock.Xr k) =
      ⟨GradedPermCat.lr J' L, rkWR J' dglBlock x' L⟩ := by
  have hJ : J = J' := funext fun u => congrArg Sigma.fst (h u)
  subst hJ
  have hx : x = x' := funext fun u => eq_of_heq (Sigma.mk.inj_iff.1 (h u)).2
  subst hx; rfl

theorem ofFn_blkE {m : ℕ} (A : Finset (Fin m)) : List.ofFn (blkE A) = sl A := by
  rw [List.ofFn_eq_map]
  exact Finset.listMap_orderEmbOfFin_finRange A rfl

/-- A rigid sphere coordinate is the basepoint. -/
theorem val_eq_base {i : ℕ} {b : Bool} (hb : b = false) (x : ↥(sphSet i b)) : x.1 = sphBase i := by
  subst hb
  simpa [sphSet] using x.2

theorem catCast_eq {A B : ContArrowCat.{0}} (h : A = B) : catCast h = castCAF h := by
  subst h; rfl

end Sig

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) {s : Fin (n + 1)} (hs : s ≠ 0)
  (hne : ∃ t, t ≠ 0 ∧ d.toFun t = s)

/-- The value of a source object. -/
abbrev oc (c : (actDR I (blockRS d s)).actionCat.Ob) : OIQ PDGL (vecI I) :=
  (show OIS0 dglBlock dglGroupConds (vecI I) (up (nz (blockRS d s).carrier)) from c).1

include hne in
theorem pred_mem_dI : s.pred hs ∈ dI (vecI I) (toPtMap d) (nz (blockRS d s).carrier) := by
  rw [nz_imageRS d I (blockRS d s)]
  change s.pred hs ∈ StableAdams.ConnectiveComplexKTheory.GammaBar.Sv (imageRS d I (blockRS d s))
  rw [Sv_image_blockRS d I hs hne]
  exact Finset.mem_singleton_self _

include hne in
set_option maxHeartbeats 8000000 in
/-- The realized `(s-1)`-coordinate of the source of the D-side comparison inside `mayU`. -/
theorem mayU_coordX (c : (actDR I (blockRS d s)).actionCat.Ob) :
    (⟨_, yx PD n (gradeOf (vecI (MonoidGamma.push d I))) (dglBlock.oIFiber dglGroupConds (vecI (MonoidGamma.push d I))
      (show OIS0 dglBlock dglGroupConds (vecI (MonoidGamma.push d I)) (up (nz (imageRS d I (blockRS d s)).carrier)) from
        (catCast (hcatJU d I)).obMap ((StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ (vecI I) (toPtMap d) (nz (blockRS d s).carrier)).obMap c)).1)
      (eSucc n (s.pred hs))⟩ : Σ k, dglBlock.Xr k) =
      ⟨GradedPermCat.lr (vecI I) (sl ((toPtMap d).pre {s.pred hs})),
        dglBlock.actR _ (rkWR (vecI I) dglBlock (xR (vecI I) dglBlock dglGroupConds (oc d I c)) (sl ((toPtMap d).pre {s.pred hs})))
          (cFullR (vecI I) dglBlock dglGroupConds (oc d I c) ((toPtMap d).pre {s.pred hs}))⟩ := by
  rw [catCast_eq]
  erw [yx_castJ (vecI_push d I) (nz_imageRS d I (blockRS d s)) (hcatJU d I)]
  refine (sigX_cast _ _).trans ?_
  have e : (show OIS0 dglBlock dglGroupConds (imgGrading (vecI I) (toPtMap d))
      (up (dI (vecI I) (toPtMap d) (nz (blockRS d s).carrier))) from
        (StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ (vecI I) (toPtMap d) (nz (blockRS d s).carrier)).obMap c).1 =
      insQ (imgGrading (vecI I) (toPtMap d)) (dI (vecI I) (toPtMap d) (nz (blockRS d s).carrier))
        (retrQ (imgGrading (vecI I) (toPtMap d)) (dI (vecI I) (toPtMap d) (nz (blockRS d s).carrier))
          (fdQ (vecI I) (toPtMap d) (oc d I c))) :=
    fdS_val dglBlock dglGroupConds (vecI I) (toPtMap d) _ c
  erw [e, (oIFiber_insQ_retrQ dglBlock dglGroupConds (imgGrading (vecI I) (toPtMap d)) _ _).2 (slotEquiv n (s.pred hs))
    (succ_mem_up.2 (pred_mem_dI d I hs hne))]
  have hx := xR_fdQ (I := vecI I) (d := toPtMap d) (B := dglBlock) (hG := dglGroupConds) (oc d I c) (s.pred hs)
  have hxr : (⟨_, xR (imgGrading (vecI I) (toPtMap d)) dglBlock dglGroupConds (fdQ (vecI I) (toPtMap d) (oc d I c))
      (s.pred hs)⟩ : Σ k, dglBlock.Xr k) = ⟨_, yx PD n (gradeOf (imgGrading (vecI I) (toPtMap d)))
        (dglBlock.oIFiber dglGroupConds (imgGrading (vecI I) (toPtMap d)) (fdQ (vecI I) (toPtMap d) (oc d I c)))
        (slotEquiv n (s.pred hs))⟩ := sigX_cast _ _
  exact hxr.symm.trans ((congrArg (Sigma.mk _) hx).trans (sigX_cast _ _))

include hne in
set_option maxHeartbeats 8000000 in
/-- **The `(s-1)`-coordinate of `mayU`**: `sphD (⊗_{u ∈ A} x_u(c)) · glG(c_A(c))`. -/
theorem mayU_coord (c : (actDR I (blockRS d s)).actionCat.Ob) :
    (⟨_, (((mayU d I hs hne).obMap c).1 (s.pred hs)).1⟩ : Σ k, SphT k) =
      ⟨GradedPermCat.lr (vecI I) (sl ((toPtMap d).pre {s.pred hs})),
        (sphGL _).act (sphD _ (rkWR (vecI I) dglBlock (xR (vecI I) dglBlock dglGroupConds (oc d I c))
          (sl ((toPtMap d).pre {s.pred hs}))))
          (glG _ (cFullR (vecI I) dglBlock dglGroupConds (oc d I c) ((toPtMap d).pre {s.pred hs})))⟩ := by
  have h0 : (mayU d I hs hne).obMap c = (castCAF (hcatRU d I hs hne)).obMap
      ((cmpDHFun (MonoidGamma.push d I) (imageRS d I (blockRS d s))).obMap ((catCast (hcatJU d I)).obMap
        ((StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ (vecI I) (toPtMap d) (nz (blockRS d s).carrier)).obMap c))) := by
    change (catCast (hcatRU d I hs hne)).obMap _ = _
    rw [catCast_eq]
  rw [h0]
  erw [sph_castR (gamI_eq d I).symm (Sv_image_blockRS d I hs hne) (hcatRU d I hs hne) _ (s.pred hs)]
  refine (sigS_castSph _ _).trans ?_
  refine (sig_sphD (mayU_coordX d I hs hne c)).trans ?_
  rw [sphD_actR]

/-- **The conjugator of HU**: `a1U` on `GL^J`, the inverse realized `GL⁺` coordinate of `mayU` on `GL⁺`. -/
def aU (c : (actDR I (blockRS d s)).actionCat.Ob) :
    (∀ t, (rigidFam n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}).G t) × GLPlus n (gamI (ptD d.toFun) (rJ I)) :=
  (a1U d I hs c, ((show _ × _ from (mayU d I hs hne).obMap c).2)⁻¹)

theorem continuous_aU : Continuous (aU d I hs hne) :=
  (continuous_a1U d I hs).prodMk (continuous_snd.comp (mayU d I hs hne).continuous_obMap).inv

set_option maxHeartbeats 8000000 in
/-- **The object condition of HU**: `mayU(c) · aU(c) = G_0(c)`. -/
theorem obj_condU (c : (actDR I (blockRS d s)).actionCat.Ob) :
    (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}).act ((mayU d I hs hne).obMap c) (aU d I hs hne c) =
      (GSig d I hs 0).obMap c := by
  refine Prod.ext (funext fun v => Subtype.ext ?_) ?_
  · by_cases hv : v = s.pred hs
    · subst hv
      have hR : ((GSig d I hs 0).obMap c).1 (s.pred hs) = phiS d I hs 0 c := Function.update_self _ _ _
      rw [hR]
      change (sphGL _).act (((mayU d I hs hne).obMap c).1 (s.pred hs)).1 (a1U d I hs c (s.pred hs)) =
        blkH _ _ _ 0
      rw [blkH_zero]
      refine sigma_val_eq (F := SphT) (z := ⟨GradedPermCat.lr (vecI I) (sl ((toPtMap d).pre {s.pred hs})),
        sphD _ (rkWR (vecI I) dglBlock (xR (vecI I) dglBlock dglGroupConds (oc d I c))
          (sl ((toPtMap d).pre {s.pred hs})))⟩) ?_ ?_
      · by_cases hA : 2 ≤ ((toPtMap d).pre {s.pred hs}).card
        · have ha : (⟨_, a1U d I hs c (s.pred hs)⟩ : Σ k, MatrixUnits k) =
              ⟨_, (glG _ (ccA (vecI I) dglBlock dglGroupConds (oc d I c) ⟨_, hA⟩))⁻¹⟩ := by
            rw [a1U_big d I hs c _ hA]; exact castMU_sig _ _
          refine (sig_sphAct (mayU_coord d I hs hne c) ha).trans ?_
          erw [← (sphGL _).act_mul]
          simp only [cFullR, hA, ↓reduceDIte, mul_inv_cancel]
          erw [(sphGL _).act_one]
        · have ha : (⟨_, a1U d I hs c (s.pred hs)⟩ : Σ k, MatrixUnits k) =
              ⟨GradedPermCat.lr (vecI I) (sl ((toPtMap d).pre {s.pred hs})), (1 : MatrixUnits _)⟩ := by
            rw [a1U_small d I hs c _ hA]; exact sig_one (eA d I _).symm
          refine (sig_sphAct (mayU_coord d I hs hne c) ha).trans ?_
          simp only [cFullR, hA, ↓reduceDIte, map_one]
          erw [(sphGL _).act_one, (sphGL _).act_one]
      · refine sig_sphD ((rkWF_ofFn (rJ I) (XU I (blockRS d s) c) _ (blkE (fA d hs))).trans ?_)
        rw [ofFn_blkE, show fA d hs = (toPtMap d).pre {s.pred hs} from (pre_eq_gPre d _).symm]
        exact sig_rkWR (fun u => (sigX_cast _ _).symm) _
    · have hd : decide (v ∈ ({s.pred hs} : Finset (Fin n))) = false :=
        decide_eq_false fun h => hv (Finset.mem_singleton.1 h)
      exact (val_eq_base hd _).trans (val_eq_base hd _).symm
  · change (show _ × _ from (mayU d I hs hne).obMap c).2 * ((show _ × _ from (mayU d I hs hne).obMap c).2)⁻¹ =
      (show _ × _ from (GSig d I hs 0).obMap c).2
    rw [mul_inv_cancel]
    rfl

set_option maxHeartbeats 8000000 in
/-- **The realized endpoint of HU is the conjugate of `G_0`**: `conjFun G_0 aU = mayU`. -/
theorem conjU_zero :
    conjFun (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}) (GSig d I hs 0) (aU d I hs hne)
      (continuous_aU d I hs hne) = mayU d I hs hne := by
  refine conjFun_eq _ _ _ _ _ (obj_condU d I hs hne) (fun f => Prod.ext (lab_condU d I hs hne f) ?_)
  have ht := (mayU d I hs hne).tgt_morMap f
  have hsr := (mayU d I hs hne).src_morMap f
  have h2 : (show _ × _ from (mayU d I hs hne).obMap ((actDR I (blockRS d s)).actionCat.tgt f)).2 =
      (show _ × _ from (mayU d I hs hne).obMap ((actDR I (blockRS d s)).actionCat.src f)).2 *
        (lab _ ((mayU d I hs hne).morMap f)).2 := by
    rw [← ht, ← hsr]; rfl
  change (lab _ ((mayU d I hs hne).morMap f)).2 *
      ((show _ × _ from (mayU d I hs hne).obMap ((actDR I (blockRS d s)).actionCat.tgt f)).2)⁻¹ =
    ((show _ × _ from (mayU d I hs hne).obMap ((actDR I (blockRS d s)).actionCat.src f)).2)⁻¹ *
      (lab _ ((rigU d I hs).morMap f)).2
  rw [h2, rigU_lab_plus, mul_one, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

end StableAdams.SectionedFibrationClassification.FracQ
