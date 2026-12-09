module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.RigidBundleDiagram
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.CollapseSquare.AllZeroBlock
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.IteratedBlockSmash
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.GammaComponentSingletonBlock
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.CollapseSquare.CollapseQuotient
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.BlockRetraction
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.CollapseSquare.RigidSquare
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.AnodynePullbackClosure
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual rigid clause-(3) data at the block `T_s`, in the sectioned-diagram adapter

For a pointed `d : 𝐦 → 𝐧`, a grade `I`, `s ≠ 0` and the block `U = T_s = d⁻¹{s} ∪ {0}` (`blockRS d s`), with the
rigid grade `J = Iv I`, the rigid pointed map `d' = ptD d` and the rigid block `G = gPre d' s'` (`s = s' + 1`):

* `svF_blockRS`, `svF_zero`: the rigid supports of `T_s` and `{0}` are `G` and `∅`;
* `rCollapse_rigid`, `rigid_rCollapse`: the corrected collapse collections correspond;
* `retr_retr_of_eq`: actual retractions between equal supports are inverse.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

section Rigid

variable {m : ℕ} (J : Fin m → ℕ)

theorem retr_retr_of_eq {A B : Finset (Fin m)} (h : A = B) :
    rigidRetrGL (I := J) A B ≫ rigidRetrGL B A = 𝟙 _ := by
  subst h; rw [rigidRetrGL_self, Category.comp_id]

theorem retr_retr_sub {A B C : Finset (Fin m)} (h : C ⊆ B) :
    rigidRetrGL (I := J) A B ≫ rigidRetrGL B C = rigidRetrGL A C := by
  refine actBar_ext _ _ (fun k e t => Prod.ext (funext fun s => Subtype.ext ?_) rfl) (fun _ _ _ => rfl)
  change (if decide (s ∈ C) then (if decide (s ∈ B) then ((x0 e t).1 s).1 else sphBase (J s))
    else sphBase (J s)) = (if decide (s ∈ C) then ((x0 e t).1 s).1 else sphBase (J s))
  by_cases hC : s ∈ C
  · simp [hC, h hC]
  · simp [hC]

theorem range_incl_le_of_empty {X G : Finset (Fin m)} (hX : X = ∅) (h : X ⊆ G) :
    SSet.Subcomplex.range (rigidInclGL (I := J) h) ≤ collapseUnion J G := by
  subst hX; exact le_collapseUnion_zsec J G

theorem range_incl_le_of_mem {X Y G : Finset (Fin m)} (hXY : X = Y) (hY : Y ∈ rigidCollapse J G) (h : X ⊆ G) :
    SSet.Subcomplex.range (rigidInclGL (I := J) h) ≤ collapseUnion J G := by
  subst hXY; exact le_collapseUnion J G hY

theorem rigF_incl_retr {S T : RS m} (h : S.carrier ⊆ T.carrier) (A : Finset (Fin m)) :
    (rigF J).map (incl h) ≫ rigidRetrGL (I := J) (svF T.carrier) A =
      rigidRetrGL (I := J) (svF S.carrier) (svF S.carrier ∩ A) ≫ rigidInclGL Finset.inter_subset_right := by
  change (rigidRetrGL (I := J) (svF S.carrier) (svF S.carrier) ≫ rigidInclGL (svF_mono h)) ≫ _ = _
  rw [rigidRetrGL_self, Category.id_comp, incl_retr_inter]

end Rigid

section Comb

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) {s : Fin (n + 1)} (hs : s ≠ 0)

theorem svF_zero : svF (zeroRS m).carrier = ∅ := by
  ext t; simp [zeroRS, Fin.succ_ne_zero]

include hs in
theorem svF_blockRS : svF (blockRS d s).carrier = gPre (ptD d.toFun) (s.pred hs) := by
  ext t
  rw [mem_gPre_ptD, Fin.succ_pred]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_blockRS]
  exact ⟨fun h => h.resolve_left (Fin.succ_ne_zero t), Or.inr⟩

theorem mem_svF {c : Finset (Fin (m + 1))} {t : Fin m} : t ∈ svF c ↔ t.succ ∈ c := by simp

/-- The pointed set `{0} ∪ (T' + 1)` of a rigid support `T'`. -/
def liftRS (T' : Finset (Fin m)) : RS m := ⟨insert 0 (T'.map (Fin.succEmb m)), Finset.mem_insert_self _ _⟩

theorem svF_liftRS (T' : Finset (Fin m)) : svF (liftRS T').carrier = T' := by
  ext t; simp [liftRS, Fin.succ_ne_zero]

theorem mem_liftRS {T' : Finset (Fin m)} {a : Fin (m + 1)} : a ∈ (liftRS T').carrier ↔ a = 0 ∨ ∃ t ∈ T', t.succ = a := by
  simp [liftRS]

/-- A pointed subset of the block lies in it as `{0} ∪ (svF T + 1)`. -/
theorem carrier_eq_lift {T : RS m} : T.carrier = (liftRS (svF T.carrier)).carrier := by
  ext a
  rw [mem_liftRS]
  constructor
  · intro ha
    by_cases h0 : a = 0
    · exact Or.inl h0
    · exact Or.inr ⟨a.pred h0, by simpa using ha, Fin.succ_pred a h0⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact T.base_mem
    · simpa using ht

include hs in
/-- **A collapsed piece of `T_s` restricts to a corrected rigid collapse piece of `G`.** -/
theorem rCollapse_rigid {T : RS m} (hT : T ∈ rCollapse d I (blockRS d s)) :
    svF T.carrier ∈ rigidCollapse (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) (gPre (ptD d.toFun) (s.pred hs)) := by
  rw [← svF_blockRS d hs]
  obtain ⟨hTU, himg⟩ := hT
  refine ⟨?_, ?_⟩
  · refine Finset.ssubset_iff_subset_ne.2 ⟨svF_mono hTU.1, fun he => hTU.2 ?_⟩
    rw [carrier_eq_lift (T := T), carrier_eq_lift (T := blockRS d s), he]
  · by_contra hcon
    simp only [not_or, not_exists, not_and, not_not] at hcon
    obtain ⟨hne, hall⟩ := hcon
    obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have htT : t.succ ∈ T.carrier := mem_svF.1 ht
    have hdt : d.toFun t.succ = s := ((mem_blockRS).1 (hTU.1 htT)).resolve_left (Fin.succ_ne_zero t)
    have hsT : s ∈ (imageRS d I T).carrier := by
      show s ∈ rigidImage d.toFun 0 I.1 T.carrier
      rw [mem_rigidImage]
      refine Or.inr ⟨hs, ⟨t.succ, htT, hdt⟩, fun a ha => ?_⟩
      by_cases h0 : a = 0
      · subst h0; exact absurd (d.map_zero.symm.trans ha) (Ne.symm hs)
      · by_cases haT : a ∈ T.carrier
        · exact Or.inl haT
        · refine Or.inr ?_
          have hmem : a.pred h0 ∈ svF (blockRS d s).carrier \ svF T.carrier := by
            refine Finset.mem_sdiff.2 ⟨mem_svF.2 ?_, fun h => haT ?_⟩
            · rw [Fin.succ_pred]; exact mem_blockRS.2 (Or.inr ha)
            · have := mem_svF.1 h; rwa [Fin.succ_pred] at this
          have h1 := hall (a.pred h0) hmem
          have e : StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I (a.pred h0) = I.1 a := by
            show I.1 (a.pred h0).succ = I.1 a
            rw [Fin.succ_pred]
          rw [← e]; exact h1
    rw [himg] at hsT
    exact hs (Finset.mem_singleton.1 hsT)

theorem liftRS_ssubset {T' : Finset (Fin m)} {U : RS m} (h : T' ⊂ svF U.carrier) :
    (liftRS T').carrier ⊂ U.carrier := by
  rw [carrier_eq_lift (T := U)]
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun a ha => ?_, fun he => ?_⟩
  · rw [mem_liftRS] at ha ⊢
    rcases ha with rfl | ⟨t, ht, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t, h.1 ht, rfl⟩
  · have := congrArg svF he
    rw [svF_liftRS, svF_liftRS] at this
    exact (Finset.ssubset_iff_subset_ne.1 h).2 this

include hs in
/-- **A corrected rigid collapse piece of `G` is a collapsed piece of `T_s`.** -/
theorem rigid_rCollapse {T' : Finset (Fin m)}
    (hT' : T' ∈ rigidCollapse (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) (gPre (ptD d.toFun) (s.pred hs))) :
    liftRS T' ∈ rCollapse d I (blockRS d s) := by
  rw [← svF_blockRS d hs] at hT'
  obtain ⟨hsub, hcase⟩ := hT'
  refine ⟨liftRS_ssubset hsub, ?_⟩
  ext b
  show b ∈ rigidImage d.toFun 0 I.1 (liftRS T').carrier ↔ b ∈ ({0} : Finset _)
  rw [mem_rigidImage, Finset.mem_singleton]
  refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
  rintro ⟨hb0, ⟨a, ha, hab⟩, hall⟩
  rw [mem_liftRS] at ha
  rcases ha with rfl | ⟨t, ht, rfl⟩
  · exact hb0 (hab.symm.trans d.map_zero)
  · rcases hcase with h0 | ⟨w, hw, hIw⟩
    · rw [h0] at ht; exact Finset.notMem_empty t ht
    · have hts : d.toFun t.succ = s :=
        (mem_blockRS.1 (mem_svF.1 (hsub.1 ht))).resolve_left (Fin.succ_ne_zero t)
      obtain ⟨hwU, hwT⟩ := Finset.mem_sdiff.1 hw
      have hws : d.toFun w.succ = s :=
        (mem_blockRS.1 (mem_svF.1 hwU)).resolve_left (Fin.succ_ne_zero w)
      rcases hall w.succ (hws.trans (hts.symm.trans hab)) with hin | hz
      · rw [mem_liftRS] at hin
        rcases hin with h | ⟨t', ht', he⟩
        · exact Fin.succ_ne_zero w h
        · exact hwT (Fin.succ_injective _ he ▸ ht')
      · exact hIw hz

end Comb

section Quot

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) {s : Fin (n + 1)} (hs : s ≠ 0)

theorem range_fpiece_le {X : Finset (Fin m)} {T : RS m} (hT : T ∈ rCollapse d I (blockRS d s)) (hX : X = svF T.carrier)
    (h : X ⊆ (svF (blockRS d s).carrier)) : SSet.Subcomplex.range (rigidInclGL (I := StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) h) ≤ fUnion d I (blockRS d s) (rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)) := by
  subst hX
  have e : rigidInclGL (I := StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) h = (rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)).map (incl hT.1.1) := (rigF_map_incl (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) hT.1.1).symm
  rw [e]
  exact le_sup_of_le_right (le_iSup (fun T : {T : RS m // T ∈ rCollapse d I (blockRS d s)} =>
    SSet.Subcomplex.range ((rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)).map (incl T.2.1.1))) ⟨T, hT⟩)

theorem range_fzsec_le {X : Finset (Fin m)} (hX : X = ∅) (h : X ⊆ (svF (blockRS d s).carrier)) :
    SSet.Subcomplex.range (rigidInclGL (I := StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) h) ≤ fUnion d I (blockRS d s) (rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)) := by
  have hX' : X = (svF (zeroRS m).carrier) := hX.trans (svF_zero (m := m)).symm
  subst hX'
  have e : rigidInclGL (I := StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) h = fzsec (blockRS d s) (rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)) := (rigF_map_incl (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) (zeroRS_le m (blockRS d s))).symm
  rw [e]
  exact le_fUnion_zsec d I (blockRS d s) (rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I))

theorem piece_retr_mem {k : SimplexCategoryᵒᵖ} {T : RS m} (h : T.carrier ⊆ (blockRS d s).carrier)
    (y : ((rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)).obj T).obj k) (A : Finset (Fin m)) :
    (rigidRetrGL (I := StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) (svF (blockRS d s).carrier) A).app k
        (((rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)).map (incl h)).app k y) ∈
      (SSet.Subcomplex.range (rigidInclGL (I := StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)
        (Finset.inter_subset_right : svF T.carrier ∩ A ⊆ A))).obj k := by
  have e := congrArg (fun φ => φ.app k y) (rigF_incl_retr (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) h A)
  exact ⟨_, e.symm⟩

include hs in
/-- **The retraction carries the sectioned collapse union into the actual rigid collapse union.** -/
theorem retr_mem_collapse {k : SimplexCategoryᵒᵖ}
    {x : ((rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)).obj (blockRS d s)).obj k}
    (hx : x ∈ (fUnion d I (blockRS d s) (rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I))).obj k) :
    (rigidRetrGL (I := StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) (svF (blockRS d s).carrier)
      (gPre (ptD d.toFun) (s.pred hs))).app k x ∈
        (collapseUnion (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) (gPre (ptD d.toFun) (s.pred hs))).obj k := by
  rcases mem_fUnion_cases d I (blockRS d s) (rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)) hx with
    ⟨b, rfl⟩ | ⟨T, hT, y, rfl⟩
  · exact range_incl_le_of_empty (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)
      (by rw [svF_zero]; exact Finset.empty_inter _) _ k (piece_retr_mem d I (zeroRS_le m (blockRS d s)) b _)
  · have hsub : svF T.carrier ⊆ (gPre (ptD d.toFun) (s.pred hs)) :=
      (svF_mono hT.1.1).trans (svF_blockRS d hs).le
    exact range_incl_le_of_mem (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) (Finset.inter_eq_left.2 hsub)
      (rCollapse_rigid d I hs hT) _ k (piece_retr_mem d I hT.1.1 y _)

include hs in
/-- **The inverse retraction carries the actual rigid collapse union into the sectioned one.** -/
theorem retr_mem_fUnion {k : SimplexCategoryᵒᵖ}
    {z : ((rigidGL m (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) (gPre (ptD d.toFun) (s.pred hs))).actionCat.singNerve).obj k}
    (hz : z ∈ (collapseUnion (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) (gPre (ptD d.toFun) (s.pred hs))).obj k) :
    (rigidRetrGL (I := StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) (gPre (ptD d.toFun) (s.pred hs))
      (svF (blockRS d s).carrier)).app k z ∈
        (fUnion d I (blockRS d s) (rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I))).obj k := by
  change z ∈ (SSet.Subcomplex.range (zsec (I := StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) (gPre (ptD d.toFun) (s.pred hs)))).obj _ ∪
    (⨆ T : {T : Finset (Fin m) // T ∈ rigidCollapse (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) (gPre (ptD d.toFun) (s.pred hs))},
      SSet.Subcomplex.range (rigidInclGL (I := StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) T.2.1.1)).obj _ at hz
  rw [Set.mem_union, CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion] at hz
  rcases hz with ⟨b, rfl⟩ | ⟨⟨T', hT'⟩, y, rfl⟩
  · have e := congrArg (fun φ => φ.app k b) (zsec_retr (I := StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)
      (gPre (ptD d.toFun) (s.pred hs)) (svF (blockRS d s).carrier))
    exact range_fzsec_le d I rfl (Finset.empty_subset _) k ⟨_, e.symm⟩
  · have e := congrArg (fun φ => φ.app k y) (incl_retr_inter (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)
      (svF (blockRS d s).carrier) hT'.1.1)
    have hsub : T' ⊆ (svF (blockRS d s).carrier) := hT'.1.1.trans (svF_blockRS d hs).ge
    have hX : T' ∩ svF (blockRS d s).carrier = svF (liftRS T').carrier :=
      (Finset.inter_eq_left.2 hsub).trans (svF_liftRS T').symm
    refine range_fpiece_le d I (rigid_rCollapse d I hs hT') hX Finset.inter_subset_right k ?_
    exact ⟨(rigidRetrGL (I := StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) T' (T' ∩ svF (blockRS d s).carrier)).app k y, e.symm⟩

end Quot
section Kappa

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) {s : Fin (n + 1)} (hs : s ≠ 0)

/-- The rigid grade. -/
abbrev rJ (I : Vec m) : Fin m → ℕ := StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I
/-- The rigid block `G = d⁻¹{s}`. -/
abbrev rG (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) {s : Fin (n + 1)} (hs : s ≠ 0) : Finset (Fin m) :=
  gPre (ptD d.toFun) (s.pred hs)

theorem fUnion_cond {k : SimplexCategoryᵒᵖ} {x : ((rigF (rJ I)).obj (blockRS d s)).obj k}
    (hx : x ∈ (fUnion d I (blockRS d s) (rigF (rJ I))).obj k) :
    (fQuotMap d I (blockRS d s) (rigF (rJ I))).app k x =
      (fQuotSec d I (blockRS d s) (rigF (rJ I))).app k ((fretr (blockRS d s) (rigF (rJ I))).app k x) :=
  congrArg (fun φ => φ.app k ⟨x, hx⟩) (pushout.condition (f := (fUnion d I (blockRS d s) (rigF (rJ I))).ι)
    (g := fUnionRetr d I (blockRS d s) (rigF (rJ I))))

theorem quot_cond_elt {A : Finset (Fin m)} {k : SimplexCategoryᵒᵖ} {z : ((rigidGL m (rJ I) A).actionCat.singNerve).obj k}
    (hz : z ∈ (collapseUnion (rJ I) A).obj k) :
    (quotMap (rJ I) A).app k z = (quotSec (rJ I) A).app k ((rigidRetrGL (I := rJ I) A ∅).app k z) :=
  congrArg (fun φ => φ.app k ⟨z, hz⟩) (quot_condition (rJ I) A)

theorem fretr_rigF : fretr (blockRS d s) (rigF (rJ I)) =
    rigidRetrGL (I := rJ I) (svF (blockRS d s).carrier) (svF (zeroRS m).carrier) :=
  rigF_map_retr (rJ I) _

include hs in
theorem kappa_w : (fUnion d I (blockRS d s) (rigF (rJ I))).ι ≫
      (rigidRetrGL (I := rJ I) (svF (blockRS d s).carrier) (rG d hs) ≫ quotMap (rJ I) (rG d hs)) =
    fUnionRetr d I (blockRS d s) (rigF (rJ I)) ≫
      (rigidRetrGL (I := rJ I) (svF (zeroRS m).carrier) ∅ ≫ quotSec (rJ I) (rG d hs)) := by
  ext k ⟨x, hx⟩
  have h1 := quot_cond_elt I (retr_mem_collapse d I hs hx)
  have h2 := congrArg (fun φ => φ.app k x) (proj_retr (I := rJ I) (svF (blockRS d s).carrier) (rG d hs))
  have h3 := congrArg (fun φ => φ.app k x)
    ((congrArg (· ≫ rigidRetrGL (I := rJ I) (svF (zeroRS m).carrier) ∅) (fretr_rigF d I)).trans
      (proj_retr (I := rJ I) (svF (blockRS d s).carrier) (svF (zeroRS m).carrier)))
  exact h1.trans (congrArg (fun y => (quotSec (rJ I) (rG d hs)).app k y) (h2.trans h3.symm))

/-- **The comparison of the sectioned quotient with the actual rigid quotient.** -/
def kappa : fQuot d I (blockRS d s) (rigF (rJ I)) ⟶ rigidQuot (rJ I) (rG d hs) :=
  pushout.desc _ _ (kappa_w d I hs)

include hs in
theorem kappaInv_w : (collapseUnion (rJ I) (rG d hs)).ι ≫
      (rigidRetrGL (I := rJ I) (rG d hs) (svF (blockRS d s).carrier) ≫ fQuotMap d I (blockRS d s) (rigF (rJ I))) =
    unionRetr (rJ I) (rG d hs) ≫
      (rigidRetrGL (I := rJ I) ∅ (svF (zeroRS m).carrier) ≫ fQuotSec d I (blockRS d s) (rigF (rJ I))) := by
  ext k ⟨z, hz⟩
  have h1 := fUnion_cond d I (retr_mem_fUnion d I hs hz)
  have hsub0 : svF (zeroRS m).carrier ⊆ svF (blockRS d s).carrier := svF_mono (zeroRS_le m _)
  have hsubE : svF (zeroRS m).carrier ⊆ (∅ : Finset (Fin m)) := by rw [svF_zero]
  have h2 := congrArg (fun φ => φ.app k z)
    ((congrArg (rigidRetrGL (I := rJ I) (rG d hs) (svF (blockRS d s).carrier) ≫ ·) (fretr_rigF d I)).trans
      (retr_retr_sub (rJ I) hsub0))
  have h3 := congrArg (fun φ => φ.app k z) (retr_retr_sub (rJ I) (A := rG d hs) hsubE)
  exact h1.trans (congrArg (fun y => (fQuotSec d I (blockRS d s) (rigF (rJ I))).app k y) (h2.trans h3.symm))

/-- The inverse comparison. -/
def kappaInv : rigidQuot (rJ I) (rG d hs) ⟶ fQuot d I (blockRS d s) (rigF (rJ I)) :=
  pushout.desc _ _ (kappaInv_w d I hs)

theorem cancel3 {X Y Z W : SSet.{0}} {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 _) (q : Y ⟶ Z) (q' : X ⟶ W)
    (r : Z ⟶ W) (hr : q ≫ r = g ≫ q') : (f ≫ q) ≫ r = q' := by
  rw [Category.assoc, hr, ← Category.assoc, h, Category.id_comp]

theorem kappa_kappaInv : kappa d I hs ≫ kappaInv d I hs = 𝟙 _ := by
  refine pushout.hom_ext ?_ ?_
  · rw [Category.comp_id, ← Category.assoc, kappa, pushout.inl_desc]
    exact cancel3 (retr_retr_of_eq (rJ I) (svF_blockRS d hs)) _ _ _ (pushout.inl_desc _ _ _)
  · rw [Category.comp_id, ← Category.assoc, kappa, pushout.inr_desc]
    exact cancel3 (retr_retr_of_eq (rJ I) svF_zero) _ _ _ (pushout.inr_desc _ _ _)

theorem kappaInv_kappa : kappaInv d I hs ≫ kappa d I hs = 𝟙 _ := by
  refine pushout.hom_ext ?_ ?_
  · rw [Category.comp_id, ← Category.assoc, kappaInv, pushout.inl_desc]
    exact cancel3 (retr_retr_of_eq (rJ I) (svF_blockRS d hs).symm) _ _ _ (pushout.inl_desc _ _ _)
  · rw [Category.comp_id, ← Category.assoc, kappaInv, pushout.inr_desc]
    exact cancel3 (retr_retr_of_eq (rJ I) svF_zero.symm) _ _ _ (pushout.inr_desc _ _ _)

instance : IsIso (kappa d I hs) := ⟨⟨kappaInv d I hs, kappa_kappaInv d I hs, kappaInv_kappa d I hs⟩⟩

end Kappa

section Data

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) {s : Fin (n + 1)} (hs : s ≠ 0)

theorem incl_barGamRes_empty {X : Finset (Fin m)} (hX : X = ∅) (h : X ⊆ rG d hs) :
    rigidInclGL (I := rJ I) h ≫ barGamRes (ptD d.toFun) (rJ I) (s.pred hs) =
      rigidRetrGL (I := rJ I) X ∅ ≫ baseGam (ptD d.toFun) (rJ I) ≫ zsec (I := gamI (ptD d.toFun) (rJ I)) {s.pred hs} := by
  subst hX
  rw [rigidRetrGL_self, Category.id_comp]
  exact barGamRes_zsec (ptD d.toFun) (rJ I) (s.pred hs)

theorem incl_barGamRes_mem {X Y : Finset (Fin m)} (hXY : X = Y) (hY : Y ∈ rigidCollapse (rJ I) (rG d hs))
    (h : X ⊆ rG d hs) :
    rigidInclGL (I := rJ I) h ≫ barGamRes (ptD d.toFun) (rJ I) (s.pred hs) =
      rigidRetrGL (I := rJ I) X ∅ ≫ baseGam (ptD d.toFun) (rJ I) ≫ zsec (I := gamI (ptD d.toFun) (rJ I)) {s.pred hs} := by
  subst hXY
  exact gamPiece_zsec (ptD d.toFun) (rJ I) (s.pred hs) hY

/-- The structural map of the rigid data: retraction onto `G`, then the actual restricted Γ map. -/
abbrev rL : (rigidGL m (rJ I) (svF (blockRS d s).carrier)).actionCat.singNerve ⟶
    (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}).actionCat.singNerve :=
  rigidRetrGL (I := rJ I) (svF (blockRS d s).carrier) (rG d hs) ≫ barGamRes (ptD d.toFun) (rJ I) (s.pred hs)

/-- The base map of the rigid data. -/
abbrev rL0 : (rigidGL m (rJ I) (svF (zeroRS m).carrier)).actionCat.singNerve ⟶
    (rigidGL n (gamI (ptD d.toFun) (rJ I)) ∅).actionCat.singNerve :=
  rigidRetrGL (I := rJ I) (svF (zeroRS m).carrier) ∅ ≫ baseGam (ptD d.toFun) (rJ I)

include hs in
theorem rig_coll_zero : rigidInclGL (I := rJ I) (svF_mono (zeroRS_le m (blockRS d s))) ≫ rL d I hs =
    rL0 d I ≫ zsec (I := gamI (ptD d.toFun) (rJ I)) {s.pred hs} := by
  rw [rL, ← Category.assoc, incl_retr_inter, Category.assoc,
    incl_barGamRes_empty d I hs (by rw [svF_zero]; exact Finset.empty_inter _), ← Category.assoc, proj_retr,
    rL0, Category.assoc]

include hs in
theorem rig_coll_piece {T : RS m} (hT : T ∈ rCollapse d I (blockRS d s)) :
    rigidInclGL (I := rJ I) (svF_mono hT.1.1) ≫ rL d I hs =
      rigidRetrGL (I := rJ I) (svF T.carrier) (svF (zeroRS m).carrier) ≫ rL0 d I ≫
        zsec (I := gamI (ptD d.toFun) (rJ I)) {s.pred hs} := by
  have hsub : svF T.carrier ⊆ rG d hs := (svF_mono hT.1.1).trans (svF_blockRS d hs).le
  rw [rL, ← Category.assoc, incl_retr_inter, Category.assoc,
    incl_barGamRes_mem d I hs (Finset.inter_eq_left.2 hsub) (rCollapse_rigid d I hs hT), ← Category.assoc, proj_retr]
  simp only [rL0, Category.assoc]
  rw [← Category.assoc (rigidRetrGL (I := rJ I) (svF T.carrier) (svF (zeroRS m).carrier)), proj_retr]

theorem rig_hL : rL d I hs ≫ rigidRetrGL (I := gamI (ptD d.toFun) (rJ I)) {s.pred hs} ∅ =
    rigidRetrGL (I := rJ I) (svF (blockRS d s).carrier) (svF (zeroRS m).carrier) ≫ rL0 d I := by
  rw [rL, Category.assoc, barGamRes_proj, ← Category.assoc, proj_retr, rL0, ← Category.assoc, proj_retr]

/-- **The actual rigid clause-(3) collapsing data at `T_s`**: the sectioned rigid GL bundle `rigF (Iv I)`, the
target singleton section `E^{{0,s}}_{d(I)}(𝐧)` with its zero section and projection, the actual restricted Γ map and
the actual base Γ map `d^B`. -/
def rigData : C3Data d I (blockRS d s) (rigF (rJ I)) where
  E := (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}).actionCat.singNerve
  B' := (rigidGL n (gamI (ptD d.toFun) (rJ I)) ∅).actionCat.singNerve
  L := rL d I hs
  L0 := rL0 d I
  σ := zsec (I := gamI (ptD d.toFun) (rJ I)) {s.pred hs}
  ρ := rigidRetrGL (I := gamI (ptD d.toFun) (rJ I)) {s.pred hs} ∅
  hcoll := ⟨(congrArg (· ≫ rL d I hs) (rigF_map_incl (rJ I) (zeroRS_le m (blockRS d s)))).trans
      (rig_coll_zero d I hs),
    fun T hT => (congrArg (· ≫ rL d I hs) (rigF_map_incl (rJ I) hT.1.1)).trans
      ((rig_coll_piece d I hs hT).trans (congrArg (· ≫ rL0 d I ≫ _) (rigF_map_retr (rJ I) (zeroRS_le m T)).symm))⟩
  hσρ := zsec_proj _
  hL := (rig_hL d I hs).trans (congrArg (· ≫ rL0 d I) (rigF_map_retr (rJ I) (zeroRS_le m (blockRS d s))).symm)

end Data

section Main

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) {s : Fin (n + 1)} (hs : s ≠ 0)

theorem rBase_iso : rigidRetrGL (I := rJ I) (svF (zeroRS m).carrier) ∅ ≫ rigidRetrGL ∅ (svF (zeroRS m).carrier) = 𝟙 _ ∧
    rigidRetrGL (I := rJ I) ∅ (svF (zeroRS m).carrier) ≫ rigidRetrGL (svF (zeroRS m).carrier) ∅ = 𝟙 _ :=
  ⟨retr_retr_of_eq (rJ I) svF_zero, retr_retr_of_eq (rJ I) svF_zero.symm⟩

instance : IsIso (rigidRetrGL (I := rJ I) (svF (zeroRS m).carrier) ∅) :=
  ⟨⟨_, (rBase_iso I).1, (rBase_iso I).2⟩⟩

set_option maxHeartbeats 800000 in
theorem kappa_pdE : fPd d I (blockRS d s) (rigData d I hs).hcoll ≫ 𝟙 _ =
    kappa d I hs ≫ pdE (ptD d.toFun) (rJ I) (s.pred hs) := by
  rw [Category.comp_id]
  refine pushout.hom_ext ?_ ?_
  · rw [quotMap_fPd]
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pdE (ptD d.toFun) (rJ I) (s.pred hs))
      (pushout.inl_desc _ _ (kappa_w d I hs))).trans ((Category.assoc _ _ _).trans
        (congrArg (rigidRetrGL (I := rJ I) (svF (blockRS d s).carrier) (rG d hs) ≫ ·)
          (pdE_fac (ptD d.toFun) (rJ I) (s.pred hs)))))).symm
  · rw [quotSec_fPd]
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pdE (ptD d.toFun) (rJ I) (s.pred hs))
      (pushout.inr_desc _ _ (kappa_w d I hs))).trans ((Category.assoc _ _ _).trans
        ((congrArg (rigidRetrGL (I := rJ I) (svF (zeroRS m).carrier) ∅ ≫ ·)
          (pdE_sec (ptD d.toFun) (rJ I) (s.pred hs))).trans (Category.assoc _ _ _).symm)))).symm

set_option maxHeartbeats 800000 in
theorem kappa_proj : fQuotProj d I (blockRS d s) (rigF (rJ I)) ≫ rigidRetrGL (I := rJ I) (svF (zeroRS m).carrier) ∅ =
    kappa d I hs ≫ quotProj (rJ I) (rG d hs) := by
  refine pushout.hom_ext ?_ ?_
  · exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ rigidRetrGL (I := rJ I) (svF (zeroRS m).carrier) ∅)
        (fQuotMap_proj d I (blockRS d s) (rigF (rJ I)))).trans
      ((congrArg (· ≫ rigidRetrGL (I := rJ I) (svF (zeroRS m).carrier) ∅) (fretr_rigF d I)).trans
        (proj_retr _ _)))).trans
      (((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ quotProj (rJ I) (rG d hs)) (pushout.inl_desc _ _ (kappa_w d I hs))).trans
        ((Category.assoc _ _ _).trans ((congrArg (rigidRetrGL (I := rJ I) (svF (blockRS d s).carrier) (rG d hs) ≫ ·)
          (quotMap_proj (rJ I) (rG d hs))).trans (proj_retr _ _))))).symm)
  · exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ rigidRetrGL (I := rJ I) (svF (zeroRS m).carrier) ∅)
        (fQuotSec_proj d I (blockRS d s) (rigF (rJ I)))).trans (Category.id_comp _))).trans
      (((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ quotProj (rJ I) (rG d hs)) (pushout.inr_desc _ _ (kappa_w d I hs))).trans
        ((Category.assoc _ _ _).trans ((congrArg (rigidRetrGL (I := rJ I) (svF (zeroRS m).carrier) ∅ ≫ ·)
          (quotSec_proj (rJ I) (rG d hs))).trans (Category.comp_id _))))).symm)

set_option maxHeartbeats 800000 in
/-- **Clause (3) of the actual rigid GL bundle at `T_s`, in the sectioned-diagram adapter**: the clause-(3) square of
`rigData` (sectioned quotient of `rigF (Iv I)`, factorization of the actual restricted Γ map, target singleton
section, actual base Γ map) is homotopy cartesian — transported from `rigid_clause3_hc` along the isomorphism
`kappa` of the sectioned quotient with `rigidQuot` and the identification of `fPd` with `pdE`. -/
theorem rigid_C3HC : C3HC (rigData d I hs) :=
  (StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _
    (pdE_proj (ptD d.toFun) (rJ I) (s.pred hs)) (𝟙 _) (rigidRetrGL (I := rJ I) (svF (zeroRS m).carrier) ∅) (𝟙 _)
    (kappa d I hs) (by simp [rigData]) (by simp [rigData, rL0]) (kappa_pdE d I hs) (kappa_proj d I hs)
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)).2
    (rigid_clause3_hc (ptD d.toFun) (rJ I) (s.pred hs))

end Main

end StableAdams.SectionedFibrationClassification.FracQ
