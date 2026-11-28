module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.Endpoints
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.MovingFamilyRetraction
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.MaySideRetraction
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet

/-!
# HU on the collapse pieces

For a pointed `d`, a grade `I`, `s ≠ 0` with nonempty preimage `A = d⁻¹{s-1}`, and a piece `T ⊆ T_s` on which the
target coordinate collapses (`PieceColl`: a positive-rank fibre coordinate outside `T`, or rank zero on all of `A`):

* `inclF` (generic): the rigid zero section as a continuous internal functor (`inclF_sn`);
* `rad_ptR`, `blkH_base`, `sph_eq_of_zero`, `rkSum_eq_zero`: the block homotopy is the basepoint at every `σ`
  once one block coordinate has vanishing radius, and the sphere of rank zero is a point;
* **`phiS_base`**: `phiS σ` is the basepoint on the raised piece, at every `σ`;
* `conjFun_precomp`, `conjFun_incl`, `conjFun_congr` (generic), `mayG_conj` (`mayG = conjFun rigG aB`);
* **`rig_piece`**, **`may_piece`**: `raise ; G_σ = lower ; rigG ; incl` and `raise ; conjFun G_σ aU = lower ; mayG ; incl`;
* **`HU_piece`**: `(ulift raise ▷ Δ[1]) ≫ HU = (ulift lower ▷ Δ[1]) ≫ HB ≫ ulift σ`.
-/

open CategoryTheory MonoidalCategory Simplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification.GradedTPC
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.Coherent
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop StableAdams.ArithmeticFractureSquare.FdCoord
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.AlgebraicPermutativeCategories.BlockPres

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

section Generic

/-- The rigid inclusion as a continuous internal functor. -/
def inclF {k : ℕ} (J : Fin k → ℕ) {R S : Finset (Fin k)} (h : R ⊆ S) :
    ContArrowFunctor (rigidGL k J R).actionCat (rigidGL k J S).actionCat :=
  actHomFunctor _ _ (Prod.map (rigidInclX h) id) ((continuous_rigidInclX h).prodMap continuous_id)
    (MonoidHom.id _) continuous_id (fun _ _ => Prod.ext (funext fun _ => Subtype.ext rfl) rfl)

theorem inclF_sn {k : ℕ} (J : Fin k → ℕ) {R S : Finset (Fin k)} (h : R ⊆ S) :
    (inclF J h).singNerveMap = rigidInclGL h := rfl

theorem rad_ptR (k : ℕ) : (rad (xMC (k + 1) (dglBlock.ptR (k + 1))) : ℝ) = 0 := by
  by_contra h
  apply coneSph_ne_of_rad _ h
  have e1 := sphD_eq_coneSph (k + 1) (dglBlock.ptR (k + 1))
  rw [sphD_ptR] at e1
  exact e1.symm

theorem rad_ptR_ne {j : ℕ} (hj : j ≠ 0) : (rad (xMC j (dglBlock.ptR j)) : ℝ) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  exact rad_ptR k

theorem blkH_base (k : ℕ) (d : Fin k → ℕ) (x : ∀ b, dglBlock.Xr (d b)) (sg : unitInterval)
    (h : ∃ b, (rad (xMC (d b) (x b)) : ℝ) = 0) : blkH k d x sg = sphBase (rkSum k d) := by
  rw [blkH, blockF, genFD_of_zero d _ h]
  exact toSph_infty _

theorem sph_eq_of_zero {N : ℕ} (h : N = 0) (z w : SphT N) : z = w := by
  subst h; exact Subsingleton.elim (α := PUnit) z w

theorem rkSum_eq_zero (k : ℕ) : ∀ (d : Fin k → ℕ), (∀ b, d b = 0) → rkSum k d = 0 := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro d h
    change d 0 + rkSum k (fun t => d t.succ) = 0
    rw [h 0, ih _ fun b => h b.succ]

variable {C C' : ContArrowCat.{0}} {k : ℕ} {J : Fin k → ℕ} {R S : Finset (Fin k)}

theorem conjFun_precomp (Ψ : ContArrowFunctor C' C) (G : ContArrowFunctor C (rigidGL k J S).actionCat)
    (a : C.Ob → _) (ha : Continuous a) :
    Ψ.comp (conjFun (rigidGL k J S) G a ha) =
      conjFun (rigidGL k J S) (Ψ.comp G) (a ∘ Ψ.obMap) (ha.comp Ψ.continuous_obMap) := by
  refine caf_ext rfl (funext fun f => ?_)
  change (show _ × _ from ((rigidGL k J S).act (G.obMap (C.src (Ψ.morMap f))) (a (C.src (Ψ.morMap f)))⁻¹,
      a (C.src (Ψ.morMap f)) * lab _ (G.morMap (Ψ.morMap f)) * (a (C.tgt (Ψ.morMap f)))⁻¹)) =
    (show _ × _ from ((rigidGL k J S).act (G.obMap (Ψ.obMap (C'.src f))) (a (Ψ.obMap (C'.src f)))⁻¹,
      a (Ψ.obMap (C'.src f)) * lab _ (G.morMap (Ψ.morMap f)) * (a (Ψ.obMap (C'.tgt f)))⁻¹))
  rw [Ψ.src_morMap, Ψ.tgt_morMap]

theorem incl_act (h : R ⊆ S) (p : (rigidGL k J R).actionCat.Ob) (g : (∀ t, (rigidFam k J R).G t) × GLPlus k J) :
    (inclF J h).obMap ((rigidGL k J R).act p g) = (rigidGL k J S).act ((inclF J h).obMap p) g :=
  Prod.ext (funext fun _ => Subtype.ext rfl) rfl

theorem conjFun_incl (h : R ⊆ S) (G : ContArrowFunctor C (rigidGL k J R).actionCat) (a : C.Ob → _)
    (ha : Continuous a) :
    (conjFun (rigidGL k J R) G a ha).comp (inclF J h) = conjFun (rigidGL k J S) (G.comp (inclF J h)) a ha :=
  caf_ext (funext fun _ => incl_act h _ _) (funext fun _ => Prod.ext (incl_act h _ _) rfl)

theorem conjFun_congr (G : ContArrowFunctor C (rigidGL k J S).actionCat) {a a' : C.Ob → _} (h : a = a')
    (ha : Continuous a) (ha' : Continuous a') :
    conjFun (rigidGL k J S) G a ha = conjFun (rigidGL k J S) G a' ha' := by
  subst h; rfl

end Generic

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) {s : Fin (n + 1)} (hs : s ≠ 0)
  (hne : ∃ t, t ≠ 0 ∧ d.toFun t = s)

/-- The conjugator of HB. -/
def aB (c : (actDR I (zeroRS m)).actionCat.Ob) :
    (∀ t, (rigidFam n (gamI (ptD d.toFun) (rJ I)) ∅).G t) × GLPlus n (gamI (ptD d.toFun) (rJ I)) :=
  (a1 d I c, ((show _ × GLPlus n (gamI (ptD d.toFun) (rJ I)) from (mayG d I).obMap c).2)⁻¹)

theorem continuous_aB : Continuous (aB d I) :=
  (continuous_a1 d I).prodMk (continuous_snd.comp (mayG d I).continuous_obMap).inv

set_option maxHeartbeats 8000000 in
/-- **`mayG` is the conjugate of `rigG`** by the HB conjugator. -/
theorem mayG_conj : conjFun (rigidGL n (gamI (ptD d.toFun) (rJ I)) ∅) (rigG d I) (aB d I) (continuous_aB d I) =
    mayG d I := by
  refine conjFun_eq _ _ _ _ _ (fun c => base_ext ?_) (fun f => Prod.ext ?_ ?_)
  · change (show _ × GLPlus n (gamI (ptD d.toFun) (rJ I)) from (mayG d I).obMap c).2 *
      ((show _ × GLPlus n (gamI (ptD d.toFun) (rJ I)) from (mayG d I).obMap c).2)⁻¹ =
      (show _ × GLPlus n (gamI (ptD d.toFun) (rJ I)) from (rigG d I).obMap c).2
    rw [mul_inv_cancel, rigG_ob_plus]
  · exact funext fun v => by
      by_cases h : 2 ≤ ((toPtMap d).pre {v}).card
      · exact lab_cond_big d I f v h
      · exact lab_cond_small d I f v h
  · have ht := (mayG d I).tgt_morMap f
    have hsr := (mayG d I).src_morMap f
    have h2 : (show _ × GLPlus n (gamI (ptD d.toFun) (rJ I)) from (mayG d I).obMap ((actDR I (zeroRS m)).actionCat.tgt f)).2 =
        (show _ × GLPlus n (gamI (ptD d.toFun) (rJ I)) from (mayG d I).obMap ((actDR I (zeroRS m)).actionCat.src f)).2 *
          (lab _ ((mayG d I).morMap f)).2 := by
      rw [← ht, ← hsr]; rfl
    change (lab _ ((mayG d I).morMap f)).2 *
        ((show _ × GLPlus n (gamI (ptD d.toFun) (rJ I)) from (mayG d I).obMap ((actDR I (zeroRS m)).actionCat.tgt f)).2)⁻¹ =
      ((show _ × GLPlus n (gamI (ptD d.toFun) (rJ I)) from (mayG d I).obMap ((actDR I (zeroRS m)).actionCat.src f)).2)⁻¹ *
        (lab _ ((rigG d I).morMap f)).2
    rw [h2, rigG_lab_plus, mul_one, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

/-- **The collapse condition on a piece `T`**: a positive-rank fibre coordinate outside `T`, or rank zero on the
whole fibre. -/
def PieceColl (T : RS m) : Prop :=
  (∃ u ∈ fA d hs, u ∉ svF T.carrier ∧ rJ I u ≠ 0) ∨ (∀ u ∈ fA d hs, rJ I u = 0)

variable {d I hs} in
/-- The raising of a piece into the block. -/
abbrev raiseP {T : RS m} (hT : T.carrier ⊆ (blockRS d s).carrier) :
    ContArrowFunctor (actDR I T).actionCat (actDR I (blockRS d s)).actionCat :=
  raiseJ (vecI I) (nz_mono hT)

/-- The lowering of a piece to the zero section. -/
abbrev lowP (T : RS m) : ContArrowFunctor (actDR I T).actionCat (actDR I (zeroRS m)).actionCat :=
  glLower I (zeroRS_le m T)

theorem XU_raise_out {T : RS m} (hT : T.carrier ⊆ (blockRS d s).carrier) (y : (actDR I T).actionCat.Ob) (u : Fin m)
    (hu : u ∉ svF T.carrier) :
    XU I (blockRS d s) ((raiseP (I := I) hT).obMap y) u = dglBlock.ptR _ := by
  change yx PD m _ (show {y // RigidY PD m (gradeOf (vecI I)) (StableAdams.ConnectiveComplexKTheory.AlgebraMay.up (nz T.carrier)) y} from
    fibSHomeo dglBlock dglGroupConds (vecI I) (StableAdams.ConnectiveComplexKTheory.AlgebraMay.up (nz T.carrier)) y).1 (eSucc m u) = _
  refine (show {y // RigidY PD m (gradeOf (vecI I)) (StableAdams.ConnectiveComplexKTheory.AlgebraMay.up (nz T.carrier)) y} from
    fibSHomeo dglBlock dglGroupConds (vecI I) (StableAdams.ConnectiveComplexKTheory.AlgebraMay.up (nz T.carrier)) y).2 (eSucc m u) ?_
  intro h
  apply hu
  have h' : u ∈ nz T.carrier := succ_mem_up.1 h
  rw [mem_svF]
  simpa [nz] using h'

set_option maxHeartbeats 4000000 in
/-- **`phiS σ` is the basepoint on a collapsed piece**, at every `σ`. -/
theorem phiS_base {T : RS m} (hT : T.carrier ⊆ (blockRS d s).carrier) (hC : PieceColl d I hs T) (sg : unitInterval)
    (y : (actDR I T).actionCat.Ob) :
    (phiS d I hs sg ((raiseP (I := I) hT).obMap y)).1 = sphBase _ := by
  rcases hC with ⟨u, huA, huT, hu0⟩ | h0
  · have hr : u ∈ Set.range (blkE (fA d hs)) := by
      rw [blkE, Finset.range_orderEmbOfFin]; exact huA
    obtain ⟨b, rfl⟩ := hr
    refine blkH_base _ _ _ sg ⟨b, ?_⟩
    change (rad (xMC (rJ I (blkE (fA d hs) b)) (XU I (blockRS d s) ((raiseP (I := I) hT).obMap y)
      (blkE (fA d hs) b))) : ℝ) = 0
    rw [XU_raise_out d I hT y _ huT]
    exact rad_ptR_ne hu0
  · exact sph_eq_of_zero (rkSum_eq_zero _ _ fun b => h0 _ (Finset.orderEmbOfFin_mem _ rfl b)) _ _

/-- Raising a piece into the block, then lowering to the zero section, is lowering the piece. -/
theorem low_raise {T : RS m} (hT : T.carrier ⊆ (blockRS d s).carrier) :
    (raiseP (I := I) hT).comp (lowU d I) = lowP I T := by
  have h := mayCAF_comp (vecI I) (S := nz T.carrier) (T := nz (blockRS d s).carrier) (V := nz (zeroRS m).carrier)
    (A := nz T.carrier) (B := nz (zeroRS m).carrier) (C := nz (zeroRS m).carrier) (nz_mono hT) (subset_refl _)
    (subset_refl _) (Finset.inter_eq_right.2 (nz_mono (zeroRS_le m T))).symm
  rw [lowerJ_self, raiseJ_self] at h
  exact h

theorem low_raise_ob {T : RS m} (hT : T.carrier ⊆ (blockRS d s).carrier) (y : (actDR I T).actionCat.Ob) :
    (lowU d I).obMap ((raiseP (I := I) hT).obMap y) = (lowP I T).obMap y :=
  congrArg (fun F : ContArrowFunctor _ _ => F.obMap y) (low_raise d I hT)

include hne in
theorem aU_raise {T : RS m} (hT : T.carrier ⊆ (blockRS d s).carrier) :
    aU d I hs hne ∘ (raiseP (I := I) hT).obMap = aB d I ∘ (lowP I T).obMap :=
  funext fun y => Prod.ext (congrArg (a1 d I) (low_raise_ob d I hT y)) (by
    change ((show _ × GLPlus n (gamI (ptD d.toFun) (rJ I)) from (mayU d I hs hne).obMap ((raiseP (I := I) hT).obMap y)).2)⁻¹ =
      ((show _ × GLPlus n (gamI (ptD d.toFun) (rJ I)) from (mayG d I).obMap ((lowP I T).obMap y)).2)⁻¹
    rw [mayU_plus, low_raise_ob])

theorem inclF_lab {k : ℕ} (J : Fin k → ℕ) {R S : Finset (Fin k)} (h : R ⊆ S) (q : (rigidGL k J R).actionCat.Mor) :
    lab _ ((inclF J h).morMap q) = lab _ q := rfl

theorem cmpDH_lab_piece {T : RS m} (hT : T.carrier ⊆ (blockRS d s).carrier) (f : (actDR I T).actionCat.Mor) :
    (lab _ ((cmpDHFun I (blockRS d s)).morMap ((raiseP (I := I) hT).morMap f))).1 =
      (lab _ ((cmpDHFun I (zeroRS m)).morMap ((lowP I T).morMap f))).1 := rfl

/-- The rigid zero section of the target as a functor. -/
abbrev sigF := inclF (gamI (ptD d.toFun) (rJ I)) (Finset.empty_subset ({s.pred hs} : Finset (Fin n)))

set_option maxHeartbeats 4000000 in
/-- **On a collapsed piece the moving functor is constant**: `raise ; G_σ = lower ; rigG ; incl`. -/
theorem rig_piece {T : RS m} (hT : T.carrier ⊆ (blockRS d s).carrier) (hC : PieceColl d I hs T) (sg : unitInterval) :
    (raiseP (I := I) hT).comp (GSig d I hs sg) = ((lowP I T).comp (rigG d I)).comp (sigF d I hs) := by
  have hobj : ∀ y, ((raiseP (I := I) hT).comp (GSig d I hs sg)).obMap y =
      (((lowP I T).comp (rigG d I)).comp (sigF d I hs)).obMap y := fun y => by
    refine Prod.ext (funext fun v => Subtype.ext ?_)
      ((GSig_ob_snd d I hs sg _).trans (rigG_ob_plus d I ((lowP I T).obMap y)).symm)
    by_cases hv : v = s.pred hs
    · subst hv
      have hR : ((GSig d I hs sg).obMap ((raiseP (I := I) hT).obMap y)).1 (s.pred hs) =
          phiS d I hs sg ((raiseP (I := I) hT).obMap y) := Function.update_self _ _ _
      change (((GSig d I hs sg).obMap ((raiseP (I := I) hT).obMap y)).1 (s.pred hs)).1 = _
      rw [hR, phiS_base d I hs hT hC sg y]
      exact (val_eq_base (decide_eq_false (Finset.notMem_empty _))
        (((rigG d I).obMap ((lowP I T).obMap y)).1 (s.pred hs))).symm
    · have hd : decide (v ∈ ({s.pred hs} : Finset (Fin n))) = false :=
        decide_eq_false fun h => hv (Finset.mem_singleton.1 h)
      exact (val_eq_base hd _).trans (val_eq_base hd _).symm
  refine caf_ext (funext hobj) (funext fun f => Prod.ext ?_ ?_)
  · exact (ContArrowFunctor.src_morMap _ f).trans ((hobj _).trans (ContArrowFunctor.src_morMap _ f).symm)
  · change lab _ ((GSig d I hs sg).morMap ((raiseP (I := I) hT).morMap f)) =
      lab _ ((sigF d I hs).morMap ((rigG d I).morMap ((lowP I T).morMap f)))
    rw [GSig_lab, rigU_lab_eq, inclF_lab, rigG_lab_eq, cmpDH_lab_piece]

set_option maxHeartbeats 4000000 in
/-- **On a collapsed piece the conjugated family is constant**: `raise ; conjFun G_σ aU = lower ; mayG ; incl`. -/
theorem may_piece {T : RS m} (hT : T.carrier ⊆ (blockRS d s).carrier) (hC : PieceColl d I hs T) (sg : unitInterval) :
    (raiseP (I := I) hT).comp (conjFun (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}) (GSig d I hs sg)
      (aU d I hs hne) (continuous_aU d I hs hne)) = ((lowP I T).comp (mayG d I)).comp (sigF d I hs) := by
  rw [conjFun_precomp, rig_piece d I hs hT hC sg,
    conjFun_congr _ (aU_raise d I hs hne hT) _ ((continuous_aB d I).comp (lowP I T).continuous_obMap),
    ← conjFun_incl, ← conjFun_precomp (lowP I T) (rigG d I) (aB d I) (continuous_aB d I), mayG_conj]

theorem tau_piece {T : RS m} (hT : T.carrier ⊆ (blockRS d s).carrier) (hC : PieceColl d I hs T) (sg : unitInterval)
    (y : (actDR I T).actionCat.Ob) :
    (conjTrans (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}) (GSig d I hs sg) (aU d I hs hne)
      (continuous_aU d I hs hne)).app ((raiseP (I := I) hT).obMap y) =
      (sigF d I hs).morMap ((tauB d I).app ((lowP I T).obMap y)) :=
  Prod.ext (congrArg (fun F : ContArrowFunctor _ _ => F.obMap y) (may_piece d I hs hne hT hC sg))
    (congrFun (aU_raise d I hs hne hT) y)

set_option maxHeartbeats 4000000 in
theorem famU_piece {T : RS m} (hT : T.carrier ⊆ (blockRS d s).carrier) (hC : PieceColl d I hs T) :
    famNatHtpy ((hcU d I hs hne).whiskerL (raiseP (I := I) hT)) =
      famNatHtpy (((FamNatCont.const (tauB d I)).whiskerR (sigF d I hs)).whiskerL (lowP I T)) :=
  famNatHtpy_congr _ _ (funext (may_piece d I hs hne hT hC)) (funext (rig_piece d I hs hT hC))
    fun sg y => tau_piece d I hs hne hT hC sg y

set_option maxHeartbeats 4000000 in
/-- **HU on a collapsed piece**: `(ulift raise ▷ Δ[1]) ≫ HU = (ulift lower ▷ Δ[1]) ≫ HB ≫ ulift σ`. -/
theorem HU_piece {T : RS m} (hT : T.carrier ⊆ (blockRS d s).carrier) (hC : PieceColl d I hs T) :
    (SSet.uliftFunctor.{1, 0}.map (raiseP (I := I) hT).singNerveMap ▷ Δ[1]) ≫ HU d I hs hne =
      (SSet.uliftFunctor.{1, 0}.map (lowP I T).singNerveMap ▷ Δ[1]) ≫ (HB d I hs ≫ (rigData d I hs).ulift.σ) := by
  have h1 : (SSet.uliftFunctor.{1, 0}.map (raiseP (I := I) hT).singNerveMap ▷ Δ[1]) ≫ HU d I hs hne =
      uliftHtpy (famNatHomotopy ((hcU d I hs hne).whiskerL (raiseP (I := I) hT))) :=
    uliftHtpy_pre _ _ _ (famNatHtpy_precomp _ _).symm
  have h2 : HB d I hs ≫ (rigData d I hs).ulift.σ =
      uliftHtpy (famNatHomotopy ((FamNatCont.const (tauB d I)).whiskerR (sigF d I hs))) :=
    uliftHtpy_post (sigF d I hs).singNerveMap _ _ ((famNatHtpy_comp _ _).symm.trans (by rw [famNatHtpy_const]; rfl))
  have h3 : (SSet.uliftFunctor.{1, 0}.map (lowP I T).singNerveMap ▷ Δ[1]) ≫
      uliftHtpy (famNatHomotopy ((FamNatCont.const (tauB d I)).whiskerR (sigF d I hs))) =
      uliftHtpy (famNatHomotopy (((FamNatCont.const (tauB d I)).whiskerR (sigF d I hs)).whiskerL (lowP I T))) :=
    uliftHtpy_pre _ _ _ (famNatHtpy_precomp _ _).symm
  exact h1.trans ((uliftHtpy_congr _ _ (famU_piece d I hs hne hT hC)).trans (h3.symm.trans
    (congrArg (fun z => (SSet.uliftFunctor.{1, 0}.map (lowP I T).singNerveMap ▷ Δ[1]) ≫ z) h2.symm)))

end StableAdams.SectionedFibrationClassification.FracQ
