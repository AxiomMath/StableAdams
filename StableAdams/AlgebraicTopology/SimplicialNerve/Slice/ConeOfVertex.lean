module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.VertexOfCone
public import StableAdams.AlgebraicTopology.SimplicialNerve.IntervalSystem.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.IntervalSystem.ToMap
import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConeFamilyExtension

@[expose] public section

/-!
# From cone vertices of `G_d(A)` to cones in `Q_d`

A vertex `g` of `G_d(A)` defines an interval system on `J_0(K) = Δ[0] ⋆ K`: objects `A` at the apex and
`d_j` at the suffix vertex `j`; on an interval from the apex to `t` with interior suffix vertices `B`
the family `g_{B ∪ {t}}`; on suffix intervals the interval maps of `d`; on the collapsed apex interval
the identity. The face laws are the cubical cone equations of `g` and the interval laws of `d`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufCone

universe v u

open SSet CubeNerve Binerve OrdJoin

variable {O : Type u} [EnrichedCategory SSet.{v} O]
variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A : O}

/-! ### Faces and coordinates -/

section Faces

universe w

variable {K' : (Δ[m] : SSet.{w}).Subcomplex}

lemma sfPart_single {a : Fin (0 + 1 + m + 1)} (h : a ≠ apex m) : sfPart {a} = {unsf a h} := by
  ext j
  rw [mem_sfPart, Finset.mem_singleton, Finset.mem_singleton]
  constructor
  · rintro rfl; exact (unsf_sf j h).symm
  · rintro rfl; exact sf_unsf a h

lemma vK_of_vL {a : Fin (0 + 1 + m + 1)} (ha : stdSimplex.face {a} ≤ LK K') (h : a ≠ apex m) :
    stdSimplex.face {unsf a h} ≤ K' := by
  have := face_of_face_join ha
  rwa [sfPart_single h] at this

lemma apex_le (a : Fin (0 + 1 + m + 1)) : apex m ≤ a := Fin.zero_le _

lemma ne_apex_of_le {a b : Fin (0 + 1 + m + 1)} (hab : a ≤ b) (ha : a ≠ apex m) : b ≠ apex m := by
  rintro rfl; exact ha (le_antisymm hab (apex_le a))

lemma sfPart_insert_of_ne {a : Fin (0 + 1 + m + 1)} (h : a ≠ apex m) (F : Finset (Fin (0 + 1 + m + 1))) :
    sfPart (insert a F) = insert (unsf a h) (sfPart F) := by
  conv_lhs => rw [← sf_unsf a h]
  exact sfPart_insert_sf _ _

lemma adm_of_cone {a b : Fin (0 + 1 + m + 1)} {M : Finset (Fin (0 + 1 + m + 1))} (h : IAdm (LK K') a b M)
    (ha : a = apex m) (hb : b ≠ apex m) : Adm K' (unsf b hb) (sfPart M) where
  lt j hj := by
    have := (h.btw _ (mem_sfPart.1 hj)).2
    rw [← sf_unsf b hb] at this
    exact sf_lt_sf.1 this
  face := by
    have := face_of_face_join h.face
    rwa [ha, sfPart_insert_apex, sfPart_insert_of_ne hb] at this

lemma iadm_of_suf {a b : Fin (0 + 1 + m + 1)} {M : Finset (Fin (0 + 1 + m + 1))} (h : IAdm (LK K') a b M)
    (ha : a ≠ apex m) (hb : b ≠ apex m) : IAdm K' (unsf a ha) (unsf b hb) (sfPart M) where
  le := by
    have := h.le
    rw [← sf_unsf a ha, ← sf_unsf b hb] at this
    exact sf_le_sf.1 this
  btw j hj := by
    have := h.btw _ (mem_sfPart.1 hj)
    rw [← sf_unsf a ha, ← sf_unsf b hb] at this
    exact ⟨sf_lt_sf.1 this.1, sf_lt_sf.1 this.2⟩
  face := by
    have := face_of_face_join h.face
    rwa [sfPart_insert_of_ne ha, sfPart_insert_of_ne hb] at this

end Faces

/-- Suffix coordinates `j` read as cone coordinates `sf j`. -/
def τM (M : Finset (Fin (0 + 1 + m + 1))) : Crd.{v} (sfPart M) → Crd.{v} M :=
  fun j => crd (sf j.1.down) (mem_sfPart.1 j.2)

lemma cv_τM {M : Finset (Fin (0 + 1 + m + 1))} {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) (j : Fin (m + 1))
    (hj : j ∈ sfPart M) (hj' : sf j ∈ M) : cv ((reindex (τM M)).app U c) (crd j hj) = cv c (crd (sf j) hj') := rfl

/-! ### The objects -/

variable (K d A) in
open scoped Classical in
/-- **The objects of the cone**: `A` at the apex, `d_j` at the suffix vertex `j`. -/
noncomputable def cX (a : Fin (0 + 1 + m + 1)) (ha : stdSimplex.face {a} ≤ LK K) : O :=
  if h : a = apex m then A else ob K d (unsf a h) (vK_of_vL ha h)

lemma cX_of_eq {a : Fin (0 + 1 + m + 1)} (h : a = apex m) (ha : stdSimplex.face {a} ≤ LK K) : cX K d A a ha = A :=
  dite_eq_left h

lemma cX_of_ne {a : Fin (0 + 1 + m + 1)} (h : a ≠ apex m) (ha : stdSimplex.face {a} ≤ LK K) :
    cX K d A a ha = ob K d (unsf a h) (vK_of_vL ha h) :=
  dite_eq_right h

/-! ### The interval maps -/

variable (g : (G K d A) _⦋0⦌)

/-- The apex intervals: `g_{B ∪ {t}}`. -/
noncomputable def ΦA {a b : Fin (0 + 1 + m + 1)} {M : Finset (Fin (0 + 1 + m + 1))} (h : IAdm (LK K) a b M)
    (ha : a = apex m) (hb : b ≠ apex m) :
    Cb.{v} M ⟶ EnrichedCategory.Hom (V := SSet.{v}) (cX K d A a h.va) (cX K d A b h.vb) :=
  lift (ProductCone.toPt _) (reindex (τM M)) ≫ g.1 (unsf b hb) (sfPart M) (adm_of_cone h ha hb) ≫
    eqToHom (homEq (cX_of_eq ha h.va).symm (cX_of_ne hb h.vb).symm)

/-- The suffix intervals: the interval maps of `d`. -/
noncomputable def ΦS {a b : Fin (0 + 1 + m + 1)} {M : Finset (Fin (0 + 1 + m + 1))} (h : IAdm (LK K) a b M)
    (ha : a ≠ apex m) (hb : b ≠ apex m) :
    Cb.{v} M ⟶ EnrichedCategory.Hom (V := SSet.{v}) (cX K d A a h.va) (cX K d A b h.vb) :=
  reindex (τM M) ≫ Iv K d _ _ _ (iadm_of_suf h ha hb) ≫
    eqToHom (homEq (cX_of_ne ha h.va).symm (cX_of_ne hb h.vb).symm)

/-- The collapsed apex interval. -/
noncomputable def ΦI {a b : Fin (0 + 1 + m + 1)} {M : Finset (Fin (0 + 1 + m + 1))} (h : IAdm (LK K) a b M)
    (ha : a = apex m) (hb : b = apex m) :
    Cb.{v} M ⟶ EnrichedCategory.Hom (V := SSet.{v}) (cX K d A a h.va) (cX K d A b h.vb) :=
  toUnit _ ≫ eId SSet.{v} (cX K d A a h.va) ≫
    eqToHom (homEq rfl ((cX_of_eq ha h.va).trans (cX_of_eq hb h.vb).symm))

open scoped Classical in
/-- **The interval maps of the cone.** -/
noncomputable def cΦ (a b : Fin (0 + 1 + m + 1)) (M : Finset (Fin (0 + 1 + m + 1))) (h : IAdm (LK K) a b M) :
    Cb.{v} M ⟶ EnrichedCategory.Hom (V := SSet.{v}) (cX K d A a h.va) (cX K d A b h.vb) :=
  if ha : a = apex m then (if hb : b = apex m then ΦI h ha hb else ΦA g h ha hb)
  else ΦS h ha (ne_apex_of_le h.le ha)

lemma cΦ_A {a b : Fin (0 + 1 + m + 1)} {M : Finset (Fin (0 + 1 + m + 1))} (h : IAdm (LK K) a b M)
    (ha : a = apex m) (hb : b ≠ apex m) : cΦ g a b M h = ΦA g h ha hb := by
  unfold cΦ; rw [dite_eq_left ha, dite_eq_right hb]

lemma cΦ_S {a b : Fin (0 + 1 + m + 1)} {M : Finset (Fin (0 + 1 + m + 1))} (h : IAdm (LK K) a b M)
    (ha : a ≠ apex m) (hb : b ≠ apex m) : cΦ g a b M h = ΦS h ha hb := by
  unfold cΦ; rw [dite_eq_right ha]

lemma cΦ_I {a b : Fin (0 + 1 + m + 1)} {M : Finset (Fin (0 + 1 + m + 1))} (h : IAdm (LK K) a b M)
    (ha : a = apex m) (hb : b = apex m) : cΦ g a b M h = ΦI h ha hb := by
  unfold cΦ; rw [dite_eq_left ha, dite_eq_left hb]

lemma ΦA_app {a b : Fin (0 + 1 + m + 1)} {M : Finset (Fin (0 + 1 + m + 1))} (h : IAdm (LK K) a b M)
    (ha : a = apex m) (hb : b ≠ apex m) {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) (y : (Δ[0] : SSet.{v}).obj U) :
    (ΦA g h ha hb).app U c = (eqToHom (homEq (cX_of_eq ha h.va).symm (cX_of_ne hb h.vb).symm)).app U
      ((g.1 (unsf b hb) (sfPart M) (adm_of_cone h ha hb)).app U
        ((y, (reindex (τM M)).app U c) : ((Δ[0] : SSet.{v}) ⊗ Cb.{v} (sfPart M) : SSet.{v}).obj U)) := by
  rw [show (ΦA g h ha hb).app U c = (eqToHom (homEq (cX_of_eq ha h.va).symm (cX_of_ne hb h.vb).symm)).app U
      ((g.1 (unsf b hb) (sfPart M) (adm_of_cone h ha hb)).app U
        (((ProductCone.toPt _).app U c, (reindex (τM M)).app U c) :
          ((Δ[0] : SSet.{v}) ⊗ Cb.{v} (sfPart M) : SSet.{v}).obj U)) from rfl,
    ProductCone.stdSimplex_zero_ext ((ProductCone.toPt _).app U c) y]

lemma ΦS_app {a b : Fin (0 + 1 + m + 1)} {M : Finset (Fin (0 + 1 + m + 1))} (h : IAdm (LK K) a b M)
    (ha : a ≠ apex m) (hb : b ≠ apex m) {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    (ΦS (d := d) (A := A) h ha hb).app U c =
      (eqToHom (homEq (cX_of_ne ha h.va).symm (cX_of_ne hb h.vb).symm)).app U
        ((Iv K d _ _ _ (iadm_of_suf h ha hb)).app U ((reindex (τM M)).app U c)) := rfl


/-! ### The laws -/

lemma eId_eqToHom_app {X X' : O} (e e' : X = X') (U : SimplexCategoryᵒᵖ) :
    (eqToHom (homEq e e')).app U ((eId SSet.{v} X).app U PUnit.unit) = (eId SSet.{v} X').app U PUnit.unit := by
  subst e; rfl

section Univ

universe w

lemma sfPart_erase_sf (M : Finset (Fin (0 + 1 + m + 1))) (j : Fin (m + 1)) :
    sfPart (M.erase (sf j)) = (sfPart M).erase j := by
  ext i
  rw [mem_sfPart, Finset.mem_erase, Finset.mem_erase, mem_sfPart]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun e => h1 (congrArg sf e), h2⟩, fun ⟨h1, h2⟩ => ⟨fun e => h1 (suf_injective e), h2⟩⟩

lemma sfPart_filter_lt (M : Finset (Fin (0 + 1 + m + 1))) (j : Fin (m + 1)) :
    sfPart (M.filter (· < sf j)) = (sfPart M).filter (· < j) := by
  ext i
  rw [mem_sfPart, Finset.mem_filter, Finset.mem_filter, mem_sfPart, sf_lt_sf]

lemma sfPart_filter_gt (M : Finset (Fin (0 + 1 + m + 1))) (j : Fin (m + 1)) :
    sfPart (M.filter (sf j < ·)) = (sfPart M).filter (j < ·) := by
  ext i
  rw [mem_sfPart, Finset.mem_filter, Finset.mem_filter, mem_sfPart, sf_lt_sf]

end Univ

/-- A point of `Δ[0]`. -/
abbrev pt0 (U : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{v}).obj U := stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)

lemma cneg (a b : Fin (0 + 1 + m + 1)) (M : Finset (Fin (0 + 1 + m + 1))) (h : IAdm (LK K) a b M) (k : Fin (0 + 1 + m + 1))
    (hk : k ∈ M) (U : SimplexCategoryᵒᵖ) (c : (Cb.{v} M).obj U) (hc : cv c (crd k hk) = cst 0 U) :
    (cΦ g a b M h).app U c = (cΦ g a b (M.erase k) (h.erase k)).app U ((resC (Finset.erase_subset k M)).app U c) := by
  have hk' : k ≠ apex m := (lt_of_le_of_lt (apex_le a) (h.btw k hk).1).ne'
  have hkj : sf (unsf k hk') = k := sf_unsf k hk'
  have hsk : sf (unsf k hk') ∈ M := by rw [hkj]; exact hk
  have hjM : unsf k hk' ∈ sfPart M := mem_sfPart.2 hsk
  have hb : b ≠ apex m := ne_apex_of_le (h.btw k hk).2.le hk'
  by_cases ha : a = apex m
  · rw [cΦ_A g h ha hb, cΦ_A g (h.erase k) ha hb, ΦA_app g h ha hb c (pt0 U), ΦA_app g _ ha hb _ (pt0 U)]
    congr 1
    rw [g.2.1 _ _ (adm_of_cone h ha hb) _ hjM U (pt0 U) _ (by rw [cv_τM c _ hjM hsk]; rw [← hc]; exact cv_crd_congr c hkj _ _)]
    refine fam_congr g.1 _ (by rw [← sfPart_erase_sf, hkj]) _ _ _ _ _ fun i hi hi' => ?_
    rfl
  · rw [cΦ_S g h ha hb, cΦ_S g (h.erase k) ha hb, ΦS_app, ΦS_app]
    congr 1
    rw [Iv_neg _ _ _ (iadm_of_suf h ha hb) _ hjM _ (by rw [cv_τM c _ hjM hsk]; rw [← hc]; exact cv_crd_congr c hkj _ _)]
    exact Iv_congr (by rw [← sfPart_erase_sf, hkj]) _ _ _ _ fun i hi hi' => rfl

lemma cpos (a b : Fin (0 + 1 + m + 1)) (M : Finset (Fin (0 + 1 + m + 1))) (h : IAdm (LK K) a b M) (k : Fin (0 + 1 + m + 1))
    (hk : k ∈ M) (U : SimplexCategoryᵒᵖ) (c : (Cb.{v} M).obj U) (hc : cv c (crd k hk) = cst 1 U) :
    (cΦ g a b M h).app U c = (eComp SSet.{v} (cX K d A a h.va) (cX K d A k (h.pre hk).vb) (cX K d A b h.vb)).app U
      ((cΦ g a k _ (h.pre hk)).app U ((resC (Finset.filter_subset _ M)).app U c),
        (cΦ g k b _ (h.suf hk)).app U ((resC (Finset.filter_subset _ M)).app U c)) := by
  have hk' : k ≠ apex m := (lt_of_le_of_lt (apex_le a) (h.btw k hk).1).ne'
  have hkj : sf (unsf k hk') = k := sf_unsf k hk'
  have hsk : sf (unsf k hk') ∈ M := by rw [hkj]; exact hk
  have hjM : unsf k hk' ∈ sfPart M := mem_sfPart.2 hsk
  have hb : b ≠ apex m := ne_apex_of_le (h.btw k hk).2.le hk'
  have hval : cv ((reindex (τM M)).app U c) (crd _ hjM) = cst 1 U := by
    rw [cv_τM c _ hjM hsk]; rw [← hc]; exact cv_crd_congr c hkj _ _
  have hlt : sfPart (M.filter (· < k)) = (sfPart M).filter (· < unsf k hk') := by
    rw [← sfPart_filter_lt, hkj]
  have hgt : sfPart (M.filter (k < ·)) = (sfPart M).filter (unsf k hk' < ·) := by
    rw [← sfPart_filter_gt, hkj]
  by_cases ha : a = apex m
  · rw [cΦ_A g h ha hb, ΦA_app g h ha hb c (pt0 U), g.2.2 _ _ (adm_of_cone h ha hb) _ hjM U (pt0 U) _ hval,
      cΦ_A g (h.pre hk) ha hk', cΦ_S g (h.suf hk) hk' hb, ΦA_app g _ ha hk' _ (pt0 U), ΦS_app]
    erw [eComp_eqToHom_app (cX_of_eq ha h.va).symm (cX_of_ne hk' (h.pre hk).vb).symm (cX_of_ne hb h.vb).symm]
    congr 2
    refine Prod.ext ?_ ?_
    · exact fam_congr g.1 _ hlt.symm _ _ _ _ _ fun i hi hi' => rfl
    · exact Iv_congr hgt.symm _ _ _ _ fun i hi hi' => rfl
  · rw [cΦ_S g h ha hb, ΦS_app, Iv_pos _ _ _ (iadm_of_suf h ha hb) _ hjM _ hval,
      cΦ_S g (h.pre hk) ha hk', cΦ_S g (h.suf hk) hk' hb, ΦS_app, ΦS_app]
    erw [eComp_eqToHom_app (cX_of_ne ha h.va).symm (cX_of_ne hk' (h.pre hk).vb).symm (cX_of_ne hb h.vb).symm]
    congr 2
    refine Prod.ext ?_ ?_
    · exact Iv_congr hlt.symm _ _ _ _ fun i hi hi' => rfl
    · exact Iv_congr hgt.symm _ _ _ _ fun i hi hi' => rfl

lemma cself (a : Fin (0 + 1 + m + 1)) (h : IAdm (LK K) a a ∅) :
    cΦ g a a ∅ h = toUnit _ ≫ eId SSet.{v} (cX K d A a h.va) := by
  by_cases ha : a = apex m
  · rw [cΦ_I g h ha ha]
    unfold ΦI
    erw [eqToHom_refl, Category.comp_id]
  · rw [cΦ_S g h ha ha]
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun c => ?_)
    rw [ΦS_app]
    have := (ISys.ofMap d).Φ_self' _ _ (iadm_of_suf h ha ha) ((reindex (τM ∅)).app U c)
    exact (congrArg (fun z => (eqToHom (homEq (cX_of_ne ha h.va).symm (cX_of_ne ha h.va).symm)).app U z) this).trans
      (eId_eqToHom_app (cX_of_ne ha h.va).symm (cX_of_ne ha h.va).symm U)

variable (K d A) in
/-- **The interval system of a cone vertex** `g` of `G_d(A)` on `J_0(K)`. -/
noncomputable def cS (g : (G K d A) _⦋0⦌) : ISys O (LK K) where
  X := cX K d A
  Φ := cΦ g
  neg := cneg g
  pos := cpos g
  self := cself g

end SufCone

end StableAdams.SectionedFibrationClassification
