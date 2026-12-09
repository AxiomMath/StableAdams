module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.InverseIntervalSystemLaws
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.GlobalCoordinates
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.ForwardMap
import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConeFamilyExtension
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The inverse map lands in `Map^R_{Q_d}(u, v)`

The map `Ψmap h : Δ[n + 1] ⋆ K → N_hc C` of `h : Sⁿ₊ → H⁺(u, v)` restricts to `d` on `K`, to the
constant cone `u` on `Δ[n] ⋆ K` (the endpoint equation `t_P = 0`), and to the cone `v` on
`{n + 1} ⋆ K`. Hence an `n`-simplex `Ψσ h` of `Map^R_{Q_d}(u, v)`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet CubeNerve Binerve SufCone Pinched CoherentMapRes OrdJoin MappingSpace

lemma eqToHom_app_bridge' {P Q R : SSet.{v}} (p : P = Q) (r₁ : R = P) (r₂ : R = Q) {U : SimplexCategoryᵒᵖ}
    (X : R.obj U) (a : P.obj U) (b : Q.obj U) (ha : a = (eqToHom r₁).app U X) (hb : b = (eqToHom r₂).app U X) :
    (eqToHom p).app U a = b := by
  subst ha hb r₁ p; rfl

/-! ### Image conditions for the collapse `Δ[n] ⋆ K → Δ[0] ⋆ K` -/

section ImgU

universe w

variable {m n : ℕ} {K : (Δ[m] : SSet.{w}).Subcomplex}

lemma constImg_suf {i : Fin (n + 1)} {t : Fin (m + 1)} {M : Finset (Fin (n + 1 + m + 1))}
    (h : IAdm (join (⊤ : (Δ[n] : SSet.{w}).Subcomplex) K) (pv m i) (sv n t) M) (k : Fin (0 + 1 + m + 1)) :
    k ∈ (sfP M).image (sv 0) ↔ (∃ s ∈ M, (joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom s = k) ∧
      (joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (pv m i) < k ∧
        k < (joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (sv n t) := by
  have hB := Adm.ofJoin h
  rw [const_pv, const_sv, Finset.mem_image]
  constructor
  · rintro ⟨j', hj', rfl⟩
    exact ⟨⟨sv n j', mem_sfP.1 hj', const_sv j'⟩, pv_lt_sv _ _, sv_lt_sv.2 (hB.lt j' hj')⟩
  · rintro ⟨⟨s, hs, rfl⟩, h₁, -⟩
    rcases vcases (m := m) s with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · rw [const_pv] at h₁; exact absurd h₁ (lt_irrefl _)
    · exact ⟨j', mem_sfP.2 hs, (const_sv j').symm⟩

lemma constImg_pre {i i' : Fin (n + 1)} {M : Finset (Fin (n + 1 + m + 1))} (k : Fin (0 + 1 + m + 1)) :
    k ∈ (∅ : Finset (Fin (0 + 1 + m + 1))) ↔ (∃ s ∈ M, (joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom s = k) ∧
      (joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (pv m i) < k ∧
        k < (joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (pv m i') := by
  simp only [Finset.notMem_empty, false_iff, not_and]
  intro _ h₁ h₂
  rw [const_pv] at h₁ h₂
  exact absurd (lt_trans h₁ h₂) (lt_irrefl _)

lemma iadm_apex0 : IAdm (join (⊤ : (Δ[0] : SSet.{w}).Subcomplex) K) (pv m (0 : Fin 1)) (pv m 0) ∅ :=
  ⟨le_rfl, fun _ h => absurd h (Finset.notMem_empty _), by
    refine face_join_of' ?_
    rw [sfP_insert_pv, sfP_insert_pv, sfP_empty, stdSimplex.face_empty]; exact bot_le⟩

lemma ini_img_suf (M : Finset (Fin (n + 1 + m + 1))) : sfP (M.image (joinHom m (ini n)).toOrderHom) = sfP M := by
  ext j
  rw [mem_sfP, mem_sfP, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, e⟩
    rcases vcases (m := m) s with ⟨i, rfl⟩ | ⟨j', rfl⟩
    · rw [joinHom_pv] at e; exact absurd e (pv_ne_sv _ _)
    · rw [joinHom_sv, sv_inj] at e; subst e; exact hs
  · intro hj; exact ⟨sv n j, hj, joinHom_sv _ j⟩

lemma last_notMem_ini_img (M : Finset (Fin (n + 1 + m + 1))) :
    pv m (Fin.last (n + 1)) ∉ M.image (joinHom m (ini n)).toOrderHom := by
  rw [Finset.mem_image]
  rintro ⟨s, -, e⟩
  rcases vcases (m := m) s with ⟨i, rfl⟩ | ⟨j', rfl⟩
  · rw [joinHom_pv, ini_apply, pv_inj] at e; exact Fin.castSucc_ne_last i e
  · rw [joinHom_sv] at e; exact pv_ne_sv _ _ e.symm

lemma fin_img_suf (M : Finset (Fin (0 + 1 + m + 1))) : sfP (M.image (joinHom m (fin n)).toOrderHom) = sfP M := by
  ext j
  rw [mem_sfP, mem_sfP, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, e⟩
    rcases vcases (m := m) s with ⟨i, rfl⟩ | ⟨j', rfl⟩
    · rw [joinHom_pv] at e; exact absurd e (pv_ne_sv _ _)
    · rw [joinHom_sv, sv_inj] at e; subst e; exact hs
  · intro hj; exact ⟨sv 0 j, hj, joinHom_sv _ j⟩

lemma iadm_img_sv {s t : Fin (m + 1)} {M : Finset (Fin (m + 1))} (h : IAdm K s t M) :
    IAdm (join (⊤ : (Δ[n + 1] : SSet.{w}).Subcomplex) K) (sv (n + 1) s) (sv (n + 1) t) (M.image (sufHom (m := m) (n + 1)).toOrderHom) where
  le := sv_le_sv.2 h.le
  btw k hk := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    exact ⟨sv_lt_sv.2 (h.btw j hj).1, sv_lt_sv.2 (h.btw j hj).2⟩
  face := by
    refine face_join_of' ?_
    rw [sfP_insert_sv, sfP_insert_sv]
    have : sfP (M.image (sufHom (m := m) (n + 1)).toOrderHom) = M := sfP_image_sv M
    rw [this]; exact h.face

lemma iadm_img_fin {a b : Fin (0 + 1 + m + 1)} {M : Finset (Fin (0 + 1 + m + 1))} (h : IAdm (join (⊤ : (Δ[0] : SSet.{w}).Subcomplex) K) a b M) :
    IAdm (join (⊤ : (Δ[n + 1] : SSet.{w}).Subcomplex) K) ((joinHom m (fin n)).toOrderHom a) ((joinHom m (fin n)).toOrderHom b)
      (M.image (joinHom m (fin n)).toOrderHom) where
  le := (fin_strictMono n).monotone h.le
  btw k hk := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    exact ⟨fin_strictMono n (h.btw j hj).1, fin_strictMono n (h.btw j hj).2⟩
  face := by
    refine face_join_of' ?_
    have := face_of_face_join' h.face
    refine le_trans ((stdSimplex.face_le_face_iff _ _).2 fun j hj => ?_) this
    rw [mem_sfP] at hj ⊢
    rcases Finset.mem_insert.1 hj with e | hj
    · rcases vcases (m := m) a with ⟨i, rfl⟩ | ⟨j', rfl⟩
      · rw [joinHom_pv] at e; exact absurd e (pv_ne_sv _ _).symm
      · rw [joinHom_sv, sv_inj] at e; subst e; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 hj with e | hj
    · rcases vcases (m := m) b with ⟨i, rfl⟩ | ⟨j', rfl⟩
      · rw [joinHom_pv] at e; exact absurd e (pv_ne_sv _ _).symm
      · rw [joinHom_sv, sv_inj] at e; subst e; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · obtain ⟨s, hs, e⟩ := Finset.mem_image.1 hj
      rcases vcases (m := m) s with ⟨i, rfl⟩ | ⟨j', rfl⟩
      · rw [joinHom_pv] at e; exact absurd e (pv_ne_sv _ _)
      · rw [joinHom_sv, sv_inj] at e; subst e
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)

lemma iadm_img_ini {a b : Fin (n + 1 + m + 1)} {M : Finset (Fin (n + 1 + m + 1))}
    (h : IAdm (join (⊤ : (Δ[n] : SSet.{w}).Subcomplex) K) a b M) :
    IAdm (join (⊤ : (Δ[n + 1] : SSet.{w}).Subcomplex) K) ((joinHom m (ini n)).toOrderHom a)
      ((joinHom m (ini n)).toOrderHom b) (M.image (joinHom m (ini n)).toOrderHom) where
  le := (ini_strictMono n).monotone h.le
  btw k hk := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    exact ⟨ini_strictMono n (h.btw j hj).1, ini_strictMono n (h.btw j hj).2⟩
  face := by
    refine face_join_of' ?_
    have := face_of_face_join' h.face
    refine le_trans ((stdSimplex.face_le_face_iff _ _).2 fun j hj => ?_) this
    rw [mem_sfP] at hj ⊢
    rcases Finset.mem_insert.1 hj with e | hj
    · rcases vcases (m := m) a with ⟨i, rfl⟩ | ⟨j', rfl⟩
      · rw [joinHom_pv] at e; exact absurd e (pv_ne_sv _ _).symm
      · rw [joinHom_sv, sv_inj] at e; subst e; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 hj with e | hj
    · rcases vcases (m := m) b with ⟨i, rfl⟩ | ⟨j', rfl⟩
      · rw [joinHom_pv] at e; exact absurd e (pv_ne_sv _ _).symm
      · rw [joinHom_sv, sv_inj] at e; subst e; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · obtain ⟨s, hs, e⟩ := Finset.mem_image.1 hj
      rcases vcases (m := m) s with ⟨i, rfl⟩ | ⟨j', rfl⟩
      · rw [joinHom_pv] at e; exact absurd e (pv_ne_sv _ _)
      · rw [joinHom_sv, sv_inj] at e; subst e
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)

end ImgU

variable {O : Type u} [EnrichedCategory SSet.{v} O]
variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A P : O}
  {uA : (G K d A) _⦋0⦌} {vP : (G K d P) _⦋0⦌} {n : ℕ}

/-! ### Interval maps of cones -/

/-- **Suffix intervals of a map from a join restricting to `d`.** -/
theorem Iv_suf_join {r : ℕ} (f : (join (⊤ : (Δ[r] : SSet.{max u v}).Subcomplex) K : SSet.{max u v}) ⟶ hcNerve.{v, u} O)
    (hf : sufIncl ⊤ K ≫ f = d) (s t : Fin (m + 1)) (M : Finset (Fin (r + 1 + m + 1)))
    (h : IAdm (join (⊤ : (Δ[r] : SSet.{max u v}).Subcomplex) K) (sv r s) (sv r t) M) {U : SimplexCategoryᵒᵖ}
    (c : (Cb.{v} M).obj U) :
    ∃ e : EnrichedCategory.Hom (V := SSet.{v}) (ob K d s (IAdm.ofSufJ h).va) (ob K d t (IAdm.ofSufJ h).vb) =
        EnrichedCategory.Hom (V := SSet.{v}) (ob _ f _ h.va) (ob _ f _ h.vb),
      (Iv _ f _ _ M h).app U c = (eqToHom e).app U ((Iv K d s t (sfP M) (IAdm.ofSufJ h)).app U (rdS.app U c)) := by
  have h1 := Iv_pull_inj (sufIncl_ι ⊤ K) (sufP_strictMono r) f s t (sfP M) (IAdm.ofSufJ h) M
    (image_sfP_of_ge h.btw) h c (rdS.app U c) (fun j hj hj' => rfl)
  have h2 := Iv_map_congr hf s t (sfP M) (IAdm.ofSufJ h) (rdS.app U c)
  refine ⟨?_, ?_⟩
  · exact homEq ((ob_map_congr hf s _).symm.trans (ob_pullF (sufIncl_ι ⊤ K) f s _))
      ((ob_map_congr hf t _).symm.trans (ob_pullF (sufIncl_ι ⊤ K) f t _))
  · rw [eqToHom_app_symm' _ _ _ h2.symm, h1, eqToHom_app_trans, eqToHom_app_trans]
    exact (eqToHom_app_id _ _).symm

/-- **The cone intervals of the cone of a cone vertex are its families.** -/
theorem Iv_xQ {X : O} (g : (G K d X) _⦋0⦌) (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) (hB : Adm K t B)
    {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} B).obj U) :
    (Iv (LK K) (xQ g).1 (pv m (0 : Fin 1)) (sv 0 t) (B.image (sv 0)) (IAdm.cone hB)).app U ((reindex (σimg B)).app U c) =
      (eqToHom (homEq (gToCone g).apex (hsuf _ (gToCone g).1.2 t hB.vert)).symm).app U
        ((g.1 t B hB).app U ((pt0 U, c) : ((Δ[0] : SSet.{v}) ⊗ Cb.{v} B : SSet.{v}).obj U)) := by
  have h5 := coneToG_app (gToCone g) t B hB (pt0 U) c
  have h6 := congrArg (fun g' : (G K d X) _⦋0⦌ => (g'.1 t B hB).app U ((pt0 U, c) :
    ((Δ[0] : SSet.{v}) ⊗ Cb.{v} B : SSet.{v}).obj U)) (coneToG_gToCone g)
  simp only at h6
  rw [← h6, h5, eqToHom_app_trans]
  exact (eqToHom_app_id _ _).symm

/-! ### The restriction to `K` -/

section Conds

variable (hh : SpU.{v} n ⟶ Hplus K d A P uA vP)

/-- **The inverse map restricts to `d` on `K`.** -/
theorem Ψmap_suf : sufIncl ⊤ K ≫ Ψmap hh = d := by
  refine maps_ext (fun a ha => (ob_pullF (sufIncl_ι ⊤ K) (Ψmap hh) a ha).trans (Xc_sv a ha)) fun a b M h U c => ?_
  let c' := gc (glo (fun _ => CubeNerve.cst 0 U) (ext0 c)) (M.image (sufHom (m := m) (n + 1)).toOrderHom)
  have h1 := Iv_pull_inj (sufIncl_ι ⊤ K) (sufP_strictMono (n + 1)) (Ψmap hh) a b M h _ rfl (iadm_img_sv h) c' c
    (fun s hs hs' => by change _ = glo _ _ (sv (n + 1) s); rw [glo_sv, ext0_mem c hs])
  have h' : IAdm (LJ K n) (sv (n + 1) a) (sv (n + 1) b) (M.image (sufHom (m := m) (n + 1)).toOrderHom) := iadm_img_sv h
  rw [h1, eqToHom_app_trans, Iv_ends (Ψmap hh) (sufHom_apply a) (sufHom_apply b) _ (iadm_img_sv h) h' c',
    eqToHom_app_trans, Iv_Ψmap, Ψm_ss]
  refine (eqToHom_app_trans _ _ _).trans ((eqToHom_app_id _ _).trans
    (Iv_congr (sfP_image_sv M) _ _ _ _ fun j hj hj' => ?_))
  change glo (n := n) (fun _ => CubeNerve.cst 0 U) (ext0 c) (sv (n + 1) j) = _
  rw [glo_sv, ext0_mem c hj']

/-! ### The restriction to the vertex `n + 1` -/

lemma fin_pv0 : (joinHom m (fin n)).toOrderHom (pv m (0 : Fin 1)) = pv m (Fin.last (n + 1)) := by
  rw [joinHom_pv]; rfl

lemma eq_sv_of_pv0_lt {k : Fin (0 + 1 + m + 1)} (h : pv m (0 : Fin 1) < k) : ∃ j, k = sv 0 j := by
  rcases vcases (m := m) k with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact absurd (pv_lt_pv.1 h) (by have := Subsingleton.elim (α := Fin (0 + 1)) i 0; subst this; exact lt_irrefl _)
  · exact ⟨j, rfl⟩

lemma eq_pv0 (i : Fin (0 + 1)) : i = 0 := Subsingleton.elim _ _

/-- **The inverse map restricts to the cone `v` on `{n + 1} ⋆ K`.** -/
theorem Ψmap_fin : jMap K (fin n) ≫ Ψmap hh = (xQ vP).1 := by
  have hX : ∀ a ha, ob (LK K) (jMap K (fin n) ≫ Ψmap hh) a ha = ob (LK K) (xQ vP).1 a ha := by
    intro a ha
    rw [ob_pullF (jMap_ι K (fin n)) (Ψmap hh) a ha, ob_Ψmap]
    rcases vcases (m := m) a with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · obtain rfl := eq_pv0 i
      rw [fin_pv0, Xc_P]
      exact (gToCone vP).apex.symm
    · have hj : stdSimplex.face {j} ≤ K := vert_of_sv ha
      rw [joinHom_sv, Xc_sv j hj]
      exact (hsuf _ (gToCone vP).1.2 j hj).symm
  refine maps_ext hX fun a b M h U c => ?_
  let c' := gc (glo (n := n) (fun _ => CubeNerve.cst 0 U) (fun j => ext0 c (sv 0 j))) (M.image (joinHom m (fin n)).toOrderHom)
  have hc' : ∀ s (hs : s ∈ M) (hs' : (joinHom m (fin n)).toOrderHom s ∈ M.image (joinHom m (fin n)).toOrderHom),
      cv c (crd s hs) = cv c' (crd _ hs') := by
    intro s hs hs'
    obtain ⟨j, rfl⟩ := eq_sv_of_pv0_lt (lt_of_le_of_lt (by
      rcases vcases (m := m) a with ⟨i, rfl⟩ | ⟨j', rfl⟩
      · obtain rfl := eq_pv0 i; exact le_rfl
      · exact (pv_lt_sv _ _).le) (h.btw s hs).1)
    change _ = glo _ _ ((joinHom m (fin n)).toOrderHom (sv 0 j))
    rw [joinHom_sv, glo_sv, ext0_mem c hs]
  have h1 := Iv_pull_inj (jMap_ι K (fin n)) (fin_strictMono n) (Ψmap hh) a b M h _ rfl (iadm_img_fin h) c' c hc'
  have hcS : ∀ j (hj : j ∈ sfP (M.image (joinHom m (fin n)).toOrderHom)) (hj' : j ∈ sfP M),
      cv (rdS.app U c') (crd j hj) = cv (rdS.app U c) (crd j hj') := by
    intro j hj hj'
    change glo (n := n) (fun _ => CubeNerve.cst 0 U) (fun j => ext0 c (sv 0 j)) (sv (n + 1) j) = _
    rw [glo_sv, ext0_mem c (mem_sfP.1 hj')]
    rfl
  rcases vcases (m := m) a with ⟨i, rfl⟩ | ⟨s, rfl⟩
  · obtain rfl := eq_pv0 i
    rcases vcases (m := m) b with ⟨i', rfl⟩ | ⟨t, rfl⟩
    · obtain rfl := eq_pv0 i'
      obtain rfl := IAdm.empty_of_eq h rfl
      have hP : IAdm (LJ K n) (pv m (Fin.last (n + 1))) (pv m (Fin.last (n + 1)))
          ((∅ : Finset (Fin (0 + 1 + m + 1))).image (joinHom m (fin n)).toOrderHom) := by
        rw [← fin_pv0]; exact iadm_img_fin h
      rw [h1, Iv_ends (Ψmap hh) fin_pv0 fin_pv0 _ (iadm_img_fin h) hP c', eqToHom_app_trans, Iv_Ψmap, Ψm_PP, Iv_self]
      exact eqToHom_app_bridge' _ _ (homEq (gToCone vP).apex.symm (gToCone vP).apex.symm)
        ((eId SSet.{v} P).app U PUnit.unit) _ _ (eqToHom_app_trans _ _ _)
        (eId_eqToHom_app (gToCone vP).apex.symm (gToCone vP).apex.symm U).symm
    · have hPt : IAdm (LJ K n) (pv m (Fin.last (n + 1))) (sv (n + 1) t) (M.image (joinHom m (fin n)).toOrderHom) := by
        rw [← fin_pv0, ← joinHom_sv (fin n) t]; exact iadm_img_fin h
      have hM : M = (sfP M).image (sv 0) := by
        ext k
        rw [Finset.mem_image]
        constructor
        · intro hk
          obtain ⟨j, rfl⟩ := eq_sv_of_pv0_lt (h.btw k hk).1
          exact ⟨j, mem_sfP.2 hk, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact mem_sfP.1 hj
      rw [h1, Iv_ends (Ψmap hh) fin_pv0 (joinHom_sv _ t) _ (iadm_img_fin h) hPt c', eqToHom_app_trans, Iv_Ψmap, Ψm_Ps,
        Iv_congr hM h (IAdm.cone (Adm.ofJoin h)) c ((reindex (σimg (sfP M))).app U (rdS.app U c))
          (fun k hk hk' => by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk'
            exact (cv_σimg (rdS.app U c) j hk' hj).symm),
        Iv_xQ vP t (sfP M) (Adm.ofJoin h) (rdS.app U c)]
      exact eqToHom_app_bridge' _ _ _ _ _ _
        ((eqToHom_app_trans _ _ _).trans (congrArg _ (fam_congr vP.1 t (fin_img_suf M) _ _ _ _ _ hcS))) rfl
  · rcases vcases (m := m) b with ⟨i', rfl⟩ | ⟨t, rfl⟩
    · exact absurd h.le (not_sv_le_pv _ _)
    · obtain ⟨e, hE⟩ := Iv_suf_join (xQ vP).1 (xQ vP).2 s t M h c
      have hst : IAdm (LJ K n) (sv (n + 1) s) (sv (n + 1) t) (M.image (joinHom m (fin n)).toOrderHom) := by
        rw [← joinHom_sv (fin n) s, ← joinHom_sv (fin n) t]; exact iadm_img_fin h
      rw [h1, Iv_ends (Ψmap hh) (joinHom_sv _ s) (joinHom_sv _ t) _ (iadm_img_fin h) hst c', eqToHom_app_trans,
        Iv_Ψmap, Ψm_ss, hE]
      exact eqToHom_app_bridge' _ _ _ _ _ _
        ((eqToHom_app_trans _ _ _).trans (congrArg _ (Iv_congr (fin_img_suf M) _ _ _ _ hcS))) rfl

end Conds

/-! ### The restriction to the initial block -/

section Ini

variable (hh : SpU.{v} n ⟶ Hplus K d A P uA vP)

lemma ini_pv (i : Fin (n + 1)) : (joinHom m (ini n)).toOrderHom (pv m i) = pv m i.castSucc := by
  rw [joinHom_pv, ini_apply]

/-- The global assignment on `Δ[n + 1] ⋆ K` of a cube point on `Δ[n] ⋆ K`. -/
def gIni {U : SimplexCategoryᵒᵖ} {M : Finset (Fin (n + 1 + m + 1))} (c : (Cb.{v} M).obj U) :
    Fin (n + 1 + 1 + m + 1) → (Δ[1] : SSet.{v}).obj U :=
  glo (fun i' => if h : i'.val < n + 1 then ext0 c (pv m (⟨i'.val, h⟩ : Fin (n + 1))) else CubeNerve.cst 0 U)
    (fun j => ext0 c (sv n j))

lemma gIni_ini {U : SimplexCategoryᵒᵖ} {M : Finset (Fin (n + 1 + m + 1))} (c : (Cb.{v} M).obj U)
    (s : Fin (n + 1 + m + 1)) : gIni c ((joinHom m (ini n)).toOrderHom s) = ext0 c s := by
  rcases vcases (m := m) s with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [ini_pv, gIni, glo_pv, dite_eq_left (show (i.castSucc).val < n + 1 from i.2)]
    rfl
  · rw [joinHom_sv, gIni, glo_sv]

/-- **The inverse map restricts to the constant cone `u` on `Δ[n] ⋆ K`.** -/
theorem Ψmap_ini : jMap K (ini n) ≫ Ψmap hh = jMap K (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ (xQ uA).1 := by
  have hX : ∀ a ha, ob (join (⊤ : (Δ[n] : SSet.{max u v}).Subcomplex) K) (jMap K (ini n) ≫ Ψmap hh) a ha =
      ob (join (⊤ : (Δ[n] : SSet.{max u v}).Subcomplex) K) (jMap K (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ (xQ uA).1) a ha := by
    intro a ha
    rw [ob_pullF (jMap_ι K (ini n)) (Ψmap hh) a ha, ob_Ψmap, ob_pullF (jMap_ι K _) _ a ha]
    rcases vcases (m := m) a with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [ini_pv, Xc_pv (castSucc_ne_last' i)]
      exact ((ob_congr (const_pv i) _ vert_apex).trans (gToCone uA).apex).symm
    · have hj : stdSimplex.face {j} ≤ K := vert_of_sv ha
      rw [joinHom_sv, Xc_sv j hj]
      exact ((ob_congr (const_sv j) _ (vert_sv hj)).trans (hsuf _ (gToCone uA).1.2 j hj)).symm
  refine maps_ext hX fun a b M h U c => ?_
  let c' := gc (gIni c) (M.image (joinHom m (ini n)).toOrderHom)
  have hc' : ∀ s (hs : s ∈ M) (hs' : (joinHom m (ini n)).toOrderHom s ∈ M.image (joinHom m (ini n)).toOrderHom),
      cv c (crd s hs) = cv c' (crd _ hs') := by
    intro s hs hs'
    change _ = gIni c ((joinHom m (ini n)).toOrderHom s)
    rw [gIni_ini, ext0_mem c hs]
  have h1i := iadm_img_ini (n := n) h
  have h1 := Iv_pull_inj (jMap_ι K (ini n)) (ini_strictMono n) (Ψmap hh) a b M h _ rfl h1i c' c hc'
  have hcS : ∀ j (hj : j ∈ sfP (M.image (joinHom m (ini n)).toOrderHom)) (hj' : j ∈ sfP M),
      cv (rdS.app U c') (crd j hj) = cv (rdS.app U c) (crd j hj') := by
    intro j hj hj'
    change gIni c (sv (n + 1) j) = _
    rw [gIni, glo_sv, ext0_mem c (mem_sfP.1 hj')]
    rfl
  rcases vcases (m := m) b with ⟨i', rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨i, rfl, -⟩ := le_pv_iff h.le
    have hii : IAdm (LJ K n) (pv m i.castSucc) (pv m i'.castSucc) (M.image (joinHom m (ini n)).toOrderHom) := by
      rw [← ini_pv, ← ini_pv]; exact h1i
    have h2 : IAdm (LK K) ((joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (pv m i))
        ((joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (pv m i')) ∅ := by
      rw [const_pv, const_pv]; exact iadm_apex0
    have h3 := Iv_pull (jMap_ι K (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)) (xQ uA).1 (pv m i) (pv m i') M h ∅ h2
      (fun k => constImg_pre (i := i) (i' := i') k) c (mkC fun k => absurd k.2 (Finset.notMem_empty _))
      (fun k hk => absurd hk (Finset.notMem_empty _))
    rw [h1, Iv_ends (Ψmap hh) (ini_pv i) (ini_pv i') _ h1i hii c', eqToHom_app_trans, Iv_Ψmap,
      Ψm_init hh _ _ (castSucc_ne_last' i) (castSucc_ne_last' i'), h3,
      Iv_ends (xQ uA).1 (const_pv i) (const_pv i') ∅ h2 iadm_apex0, Iv_self]
    exact eqToHom_app_bridge _ _ _ _ ((eId SSet.{v} A).app U PUnit.unit) _ _ (eqToHom_app_trans _ _ _)
      ((congrArg _ (eId_eqToHom_app (gToCone uA).apex.symm (gToCone uA).apex.symm U).symm).trans
        (eqToHom_app_trans _ _ _))
  · rcases vcases (m := m) a with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · have hit : IAdm (LJ K n) (pv m i.castSucc) (sv (n + 1) t) (M.image (joinHom m (ini n)).toOrderHom) := by
        rw [← ini_pv, ← joinHom_sv (ini n) t]; exact h1i
      have hc0 : IAdm (LK K) (pv m (0 : Fin 1)) (sv 0 t) ((sfP M).image (sv 0)) := IAdm.cone (Adm.ofJoin h)
      have h2 : IAdm (LK K) ((joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (pv m i))
          ((joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (sv n t)) ((sfP M).image (sv 0)) := by
        rw [const_pv, const_sv]; exact hc0
      let c2 : (Cb.{v} ((sfP M).image (sv 0))).obj U := (reindex (σimg (sfP M))).app U (rdS.app U c)
      have h3 := Iv_pull (jMap_ι K (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)) (xQ uA).1 (pv m i) (sv n t) M h _ h2
        (constImg_suf h) c c2 (fun k hk t' => by
          obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hk
          rw [show cv c2 (crd (sv 0 j') hk) = cv c (crd (sv n j') (mem_sfP.1 hj')) from cv_σimg _ j' hk hj']
          constructor
          · intro h₁; exact ⟨sv n j', mem_sfP.1 hj', const_sv j', h₁⟩
          · rintro ⟨s, hs, e', h₁⟩
            rcases vcases (m := m) s with ⟨i'', rfl⟩ | ⟨j'', rfl⟩
            · rw [const_pv] at e'; exact absurd e' (pv_ne_sv _ _)
            · rw [const_sv, sv_inj] at e'
              subst e'
              exact h₁)
      have hP : ext0 c' (pv m (Fin.last (n + 1))) = CubeNerve.cst 0 U := ext0_notMem _ (last_notMem_ini_img M)
      rw [h1, Iv_ends (Ψmap hh) (ini_pv i) (joinHom_sv _ t) _ h1i hit c', eqToHom_app_trans, Iv_Ψmap,
        Ψm_is hh _ (castSucc_ne_last' i), h3, Iv_ends (xQ uA).1 (const_pv i) (const_sv t) _ h2 hc0,
        Iv_xQ uA t (sfP M) (Adm.ofJoin h) (rdS.app U c)]
      have key : (gh hh t (sfP (M.image (joinHom m (ini n)).toOrderHom)) (Adm.ofJoin hit)).app U
          (((ext0 c' (pv m (Fin.last (n + 1))), nf lab (padv i.castSucc (ext0 c'))), rdS.app U c') :
            (((Δ[1] : SSet.{v}) ⊗ SpU.{v} n) ⊗ Cb.{v} _ : SSet.{v}).obj U) =
          (uA.1 t (sfP M) (Adm.ofJoin h)).app U ((pt0 U, rdS.app U c) :
            ((Δ[0] : SSet.{v}) ⊗ Cb.{v} (sfP M) : SSet.{v}).obj U) := by
        rw [hP]
        exact (gh_zero hh t _ _ _ _).trans (fam_congr uA.1 t (ini_img_suf M) _ _ _ _ _ hcS)
      exact eqToHom_app_bridge _ _ _ _ _ _ _ ((congrArg _ (congrArg _ key)).trans (eqToHom_app_trans _ _ _))
        (eqToHom_app_trans _ _ _)
    · have hf : sufIncl ⊤ K ≫ (jMap K (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ (xQ uA).1) = d := by
        rw [← Category.assoc, sufIncl_jMap]; exact (xQ uA).2
      obtain ⟨e, hE⟩ := Iv_suf_join _ hf s t M h c
      have hst : IAdm (LJ K n) (sv (n + 1) s) (sv (n + 1) t) (M.image (joinHom m (ini n)).toOrderHom) := by
        rw [← joinHom_sv (ini n) s, ← joinHom_sv (ini n) t]; exact h1i
      rw [h1, Iv_ends (Ψmap hh) (joinHom_sv _ s) (joinHom_sv _ t) _ h1i hst c', eqToHom_app_trans,
        Iv_Ψmap, Ψm_ss, hE]
      exact eqToHom_app_bridge' _ _ _ _ _ _
        ((eqToHom_app_trans _ _ _).trans (congrArg _ (Iv_congr (ini_img_suf M) _ _ _ _ hcS))) rfl

end Ini

/-- **The simplex of `Map^R_{Q_d}(u, v)` of a map `h : Sⁿ₊ → H⁺(u, v)`.** -/
noncomputable def Ψσ (hh : SpU.{v} n ⟶ Hplus K d A P uA vP) : (RM uA vP).obj (op ⦋n⦌) :=
  ⟨⟨Ψmap hh, Ψmap_suf hh⟩, Subtype.ext (Ψmap_ini hh), Subtype.ext (Ψmap_fin hh)⟩

lemma φσ_Ψσ (hh : SpU.{v} n ⟶ Hplus K d A P uA vP) : φσ (Ψσ hh) = Ψmap hh := rfl

end SufComma

end StableAdams.SectionedFibrationClassification
