module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.HomNormalWord
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.DegeneracyInvariance
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.Splitting

@[expose] public section

/-!
# `𝔖Rⁿ(r0, r1) ≅ Sⁿ₊` as simplicial sets

* `normB_face`: the normal form of `φ^*` of the bead of a positive flag `B` is the bead of the
  pinched restriction `B.restrict φ` (split at the renormalization joint `max B_{φ(0)}`, the left
  part collapses to the base point, the right part is the visible face);
* `Φ_face`: hence `B ↦ Φ B = rz (wD B)` is simplicial;
* **`rconeIso n : 𝔖Rⁿ(r0, r1) ≅ CoherentMapRes.SpU n`**, the inverse of the comparison `rconeHom`.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.SectionedFibrationClassification.Pinched StableAdams.SectionedFibrationClassification.CoherentMapRes

variable {n q : ℕ}

/-- **The normal form of a face of a right-cone bead** is the bead of the pinched restriction. -/
theorem normB_face (B : Flag (Lb.{u} n) q) (m : ℕ) (hm : (B.B (Fin.last q)).card = m + 1) {k : ℕ}
    (φ : ⦋k⦌ ⟶ ⦋q⦌) (m' : ℕ) (hm' : ((B.restrict φ.toOrderHom).B (Fin.last k)).card = m' + 1) :
    normB (m + 1) (ts.{u} (gB B m hm) (gB_last B m hm)) ((flD B m hm).reidx φ) =
      [beadD (B.restrict φ.toOrderHom) m' hm'] := by
  classical
  set B' := B.restrict φ.toOrderHom with hB'
  set G := (flD B m hm).reidx φ with hG
  have hGS : ∀ i s, s ∈ G.S i ↔ (gB B m hm).toOrderHom s ∈ Vt B (φ.toOrderHom i) :=
    fun i s => mem_flD B m hm _ s
  have hr' : B'.r ∈ B.B (φ.toOrderHom 0) := Finset.max'_mem _ (B.nonempty _)
  obtain ⟨j, hj⟩ := gB_surj B m hm ((cs_mem_Vt B _ _).2 (B.mono (Fin.le_last _) hr'))
  have hjb : j ∈ G.bot := (hGS 0 j).2 (by rw [hj]; exact (cs_mem_Vt _ _ _).2 hr')
  have hjle : j.val ≤ m + 1 := Nat.le_of_lt_succ j.isLt
  rw [normB_split (m + 1) _ G j (m + 1 - j.val) (by omega) hjb]
  -- the left part is the base point
  have hL : (RC.{u} n).map (ivl 0 j.val (m + 1) (by omega)).op (ts (gB B m hm) (gB_last B m hm)) =
      bp n j.val := by
    refine map_ts_neg _ _ _ ?_
    change (gB B m hm).toOrderHom ((ivl 0 j.val (m + 1) _).toOrderHom (Fin.last _)) ≠ _
    rw [show (ivl 0 j.val (m + 1) (by omega)).toOrderHom (Fin.last _) = j from Fin.ext (by simp), hj]
    exact cs_ne_last _
  rw [hL, show bp.{u} n j.val = (RC.{u} n).map (SimplexCategory.const ⦋j.val⦌ ⦋0⦌ 0).op (bp n 0)
    from rfl, normB_ep (SimplexCategory.const ⦋j.val⦌ ⦋0⦌ 0) (Subsingleton.elim (α := Fin 1) _ _)
      (Subsingleton.elim (α := Fin 1) _ _), normB_zero, List.nil_append,
    rp_eq]
  -- the right part is the visible face
  let P : Finset (Fin (m + 2)) :=
    Finset.univ.filter fun s => (gB B m hm).toOrderHom s ∈ Vt B' (Fin.last k)
  have hPimg : Vt B' (Fin.last k) = P.image (gB B m hm).toOrderHom := by
    ext y
    rw [Finset.mem_image]
    constructor
    · intro hy
      have hy' := (mem_Vt_restrict B φ.toOrderHom _ y).1 hy
      obtain ⟨s, hs⟩ := gB_surj B m hm (Vt_mono B (Fin.le_last _) hy'.1)
      exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs ▸ hy⟩, hs⟩
    · rintro ⟨s, hs, rfl⟩
      exact (Finset.mem_filter.1 hs).2
  have hP : P.card = m' + 1 + 1 := by
    rw [← card_VtL B' m' hm', hPimg, Finset.card_image_of_injective _ (gB_inj B m hm)]
  let e := emb P (m' + 1) hP
  have : Mono (gB B m hm) := emb_mono _ _ _
  have hge : e ≫ gB B m hm = gB B' m' hm' :=
    emb_unique _ _ _ _ fun t => (Finset.mem_filter.1 (emb_mem P (m' + 1) hP t)).2
  have hge' : ∀ t, (gB B m hm).toOrderHom (e.toOrderHom t) = (gB B' m' hm').toOrderHom t :=
    fun t => by rw [← hge]; rfl
  have h0e : e.toOrderHom 0 ∈ G.S 0 := by
    rw [hGS, hge', gB_zero, cs_mem_Vt]; exact hr'
  have hle : e.toOrderHom (Fin.last _) ∈ G.S 0 := by
    rw [hGS, hge', gB_last]; exact last_mem_Vt _ _
  have hcond : ∀ s ∈ G.top, (∃ t, (ivl j.val (m + 1 - j.val) (m + 1) (by omega)).toOrderHom t = s) ↔
      (∃ t, e.toOrderHom t = s) := by
    intro s hs
    rw [ivl_range]
    have hsP : (∃ t, e.toOrderHom t = s) ↔ s ∈ P :=
      ⟨fun ⟨t, ht⟩ => ht ▸ emb_mem P (m' + 1) hP t, fun h => emb_surj P (m' + 1) hP h⟩
    rw [hsP, Finset.mem_filter, mem_Vt_restrict, ← (hGS _ s)]
    have hrj : cs B'.r = (gB B m hm).toOrderHom j := hj.symm
    have hsm : StrictMono (gB B m hm).toOrderHom := emb_strictMono _ _ _
    rw [hrj, hsm.le_iff_le]
    simp only [Finset.mem_univ, true_and, hs]
    constructor
    · rintro ⟨h1, -⟩; exact Fin.le_iff_val_le_val.2 h1
    · intro h1; exact ⟨Fin.le_iff_val_le_val.1 h1, by have := s.isLt; omega⟩
  rw [normB_pull_same _ G _ e _ _ h0e hle hcond]
  have hτ : (RC.{u} n).map e.op (ts (gB B m hm) (gB_last B m hm)) =
      ts (gB B' m' hm') (gB_last B' m' hm') := by
    rw [map_ts_pos _ _ _ (by rw [hge]; exact gB_last B' m' hm')]
    exact ts_eq hge _ _
  have hF : G.pull e h0e hle = flD B' m' hm' := by
    refine Fl.ext' (funext fun t => Finset.ext fun s => ?_)
    rw [Fl.mem_pull, hGS, mem_flD, hge', mem_Vt_restrict]
    exact ⟨fun h => ⟨h, ((mem_Vt_restrict B φ.toOrderHom _ _).1 (gB_mem B' m' hm' s)).2⟩,
      fun h => h.1⟩
  rw [hτ, hF]
  exact normB_normal (beadD B' m' hm') (beadD_normal B' m' hm')

/-! ### The simplicial isomorphism -/

/-- The hom simplicial set `𝔖Rⁿ(r0, r1)`. -/
abbrev RH (n : ℕ) : SSet.{u} :=
  EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk (r0 n) : Rig (RC.{u} n)) (Rig.mk (r1 n))

/-- The `q`-simplex of `𝔖Rⁿ(r0, r1)` of a positive normal flag. -/
noncomputable def Φ (B : Flag (Lb.{u} n) q) : (RH.{u} n).obj (op ⦋q⦌) :=
  nfEquiv q _ _ (wD B (mB B) (hmB B))

lemma nfF_Φ (B : Flag (Lb.{u} n) q) : (nfF q).map (Φ B) = [beadD B (mB B) (hmB B)] :=
  nfF_rz _ _ _ _ (wD B (mB B) (hmB B)).2.1

lemma rh_ext_nf {f f' : (RH.{u} n).obj (op ⦋q⦌)}
    (h : (nfF q).map (X := mkO _ q (r0 n)) (Y := mkO _ q (r1 n)) f = (nfF q).map f') : f = f' := by
  rw [← (nfEquiv q _ _).apply_symm_apply f, ← (nfEquiv q _ _).apply_symm_apply f']
  congr 1
  apply Subtype.ext
  rw [nfEquiv_symm, nfEquiv_symm]
  exact h

/-- **`Φ` is simplicial**: faces and degeneracies are the pinched restriction. -/
theorem Φ_face (B : Flag (Lb.{u} n) q) {k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) :
    (RH.{u} n).map φ.op (Φ B) = Φ (B.restrict φ.toOrderHom) := by
  apply rh_ext_nf
  rw [nfF_Φ]
  refine (nf_face φ [beadD B (mB B) (hmB B)] (r0 n) (r1 n) (wD B (mB B) (hmB B)).2.2).trans ?_
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact normB_face B _ _ φ _ _

/-- **The comparison `Sⁿ₊ ⟶ 𝔖Rⁿ(r0, r1)`.** -/
noncomputable def rconeHom (n : ℕ) : SpU.{u} n ⟶ RH.{u} n where
  app U := ↾fun B => Φ (q := U.unop.len) B
  naturality U V θ := by
    ext B
    exact (Φ_face (q := U.unop.len) B θ.unop).symm

lemma rconeHom_bijective (U : SimplexCategoryᵒᵖ) : Function.Bijective ((rconeHom.{u} n).app U) := by
  refine ⟨fun B B' h => wD_inj ((nfEquiv _ _ _).injective h), fun f => ?_⟩
  obtain ⟨B, hB⟩ := nword_eq ((nfEquiv U.unop.len _ _).symm f)
  refine ⟨B, ?_⟩
  change nfEquiv _ _ _ (wD B (mB B) (hmB B)) = f
  rw [← hB, Equiv.apply_symm_apply]

instance isIso_rconeHom : IsIso (rconeHom.{u} n) := by
  have : ∀ U, IsIso ((rconeHom.{u} n).app U) := fun U =>
    (isIso_iff_bijective _).2 (rconeHom_bijective U)
  exact NatIso.isIso_of_isIso_app _

/-- **The rigidified right cone**: `𝔖Rⁿ(0, 1) ≅ Sⁿ₊` (positive normal flags). -/
noncomputable def rconeIso (n : ℕ) : RH.{u} n ≅ SpU.{u} n := (asIso (rconeHom.{u} n)).symm

end StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone
