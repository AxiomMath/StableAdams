module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.ForwardMap
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.IntervalMapsPullback
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.DegreewiseEquiv
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The operator law

For an ordinal map `θ : [l] → [n]`, the operator `θ ⋆ [0] ⋆ id` on `Δ[n + 1] ⋆ K` acts on the interval
from the first vertex to a suffix vertex (or to `n + 1`) by the direct image of the initial-block
coordinates, normalized by the image `θ(0)` of the first vertex, while `n + 1` and the suffix vertices
are fixed. On the initial cube this is the retained transformation `Tθ` of the ordinary case, whose
normal form is the direct image of normal flags (`nfU_flagMap`). Hence the identification is simplicial,
for arbitrary ordinal maps, including repetitions and a collapsed initial block.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet CubeNerve Binerve SufCone Pinched CoherentMapRes OrdJoin MappingSpace

/-! ### The cube transformation of an ordinal map -/

section Tθ

variable {l n : ℕ} (θ : ⦋l⦌ ⟶ ⦋n⦌)

/-- **The cube transformation** `Qˡ → Qⁿ` of `θ`: direct image of the initial coordinates, padded at
`θ(0)` (the retained ordinary-case transformation). -/
noncomputable def Tθ : cube.{v} l ⟶ cube.{v} n :=
  eCube ≫ dir (extU θ) ⟨p0⟩ ⟨pL⟩ p0_le_pL ≫ pad (extU θ p0) (extU θ pL) (extU_pL.{v} θ)

lemma nf_Tθ {U : SimplexCategoryᵒᵖ} (z : (cube.{v} l).obj U) :
    nf lab ((Tθ θ).app U z) = (nf lab z).image (labU.{v} θ) :=
  (congrArg (fun f => f.app U z) (nfU_flagMap.{v} θ)).symm

lemma Tθ_one {U : SimplexCategoryᵒᵖ} (z : (cube.{v} l).obj U) (i : Fin n)
    (h : (θ.toOrderHom 0).castSucc = i.succ.castSucc) : (Tθ θ).app U z i = CubeNerve.cst 1 U := by
  have hp : pos.{v} i = extU θ p0 := by rw [extU_p0]; exact ULift.ext h.symm
  change (pad (extU θ p0) (extU θ pL) (extU_pL.{v} θ)).app U _ i = _
  rw [pad_val, dite_eq_right (by rw [← hp]; exact lt_irrefl _), ite_eq_left hp]

lemma Tθ_iv {U : SimplexCategoryᵒᵖ} (z : (cube.{v} l).obj U) (i : Fin n)
    (h : (θ.toOrderHom 0).castSucc < i.succ.castSucc) (t : Fin (U.unop.len + 1)) :
    iv ((Tθ θ).app U z i) t = 1 ↔ ∃ j : Fin l, θ.toOrderHom j.succ = i.succ ∧ iv (z j) t = 1 := by
  have hp : extU.{v} θ p0 < pos i := by rw [extU_p0]; exact h
  change ival ((pad (extU θ p0) (extU θ pL) (extU_pL.{v} θ)).app U _ i) t = 1 ↔ _
  rw [ival_pad, dite_eq_left hp]
  change (stdSimplex.objEquiv (cv ((dir (extU θ) ⟨p0⟩ ⟨pL⟩ p0_le_pL).app U _) _)).toOrderHom t = 1 ↔ _
  rw [dir_val]
  constructor
  · intro h1
    by_contra hne
    rw [ite_eq_right] at h1
    · exact absurd h1 (by decide)
    · rintro ⟨s, hs, h2⟩
      refine hne ⟨idx s, ?_, ?_⟩
      · have e1 : extU.{v} θ (pos (idx s)) = pos i := by rw [pos_idx]; exact hs
        rw [show pos (idx s) = ULift.up (idx s).succ.castSucc from rfl, extU_castSucc] at e1
        exact Fin.castSucc_injective _ (congrArg ULift.down e1)
      · exact h2
  · rintro ⟨j, hj, h2⟩
    rw [ite_eq_left]
    refine ⟨⟨pos j, p0_lt_pos.{v} j, pos_lt_pL.{v} j⟩, ?_, ?_⟩
    · change extU.{v} θ (ULift.up j.succ.castSucc) = pos i
      rw [extU_castSucc]; exact ULift.ext (congrArg Fin.castSucc hj)
    · change ival (z (idx _)) t = 1
      rw [idx_pos]; exact h2

lemma Tθ_zero {U : SimplexCategoryᵒᵖ} (z : (cube.{v} l).obj U) (i : Fin n)
    (h : (θ.toOrderHom 0).castSucc < i.succ.castSucc) (hne : ∀ j : Fin l, θ.toOrderHom j.succ ≠ i.succ) :
    (Tθ θ).app U z i = CubeNerve.cst 0 U := by
  apply iv_ext
  intro t
  rw [Tθ_iv θ z i h]
  constructor
  · rintro ⟨j, hj, -⟩; exact absurd hj (hne j)
  · intro h1; exact absurd h1 (by change ¬ (0 : Fin 2) = 1; decide)

end Tθ

/-! ### Interval maps of an operator image -/

section MapU

universe w

variable {m l n : ℕ} {K : (Δ[m] : SSet.{w}).Subcomplex} (θ : ⦋l⦌ ⟶ ⦋n⦌)

lemma extθ_pv (i : Fin (l + 1 + 1)) :
    (joinHom m (ext θ)).toOrderHom (pv m i) = pv m ((ext θ).toOrderHom i) := joinHom_pv _ i

lemma extθ_sv (j : Fin (m + 1)) : (joinHom m (ext θ)).toOrderHom (sv (l + 1) j) = sv (n + 1) j := joinHom_sv _ j

lemma extθ_zero : (joinHom m (ext θ)).toOrderHom (pv m (0 : Fin (l + 1 + 1))) = pv m (θ.toOrderHom 0).castSucc := by
  rw [extθ_pv, show (0 : Fin (l + 1 + 1)) = (0 : Fin (l + 1)).castSucc from rfl, ext_apply_castSucc]

lemma sfP_sub_extθ (F : Finset (Fin (l + 1 + 1 + m + 1))) (F' : Finset (Fin (n + 1 + 1 + m + 1)))
    (hF : F' ⊆ F.image (joinHom m (ext θ)).toOrderHom) : sfP F' ⊆ sfP F := by
  intro j hj
  obtain ⟨s, hs, e⟩ := Finset.mem_image.1 (hF (mem_sfP.1 hj))
  rcases vcases (m := m) s with ⟨i, rfl⟩ | ⟨j', rfl⟩
  · rw [extθ_pv] at e; exact absurd e (pv_ne_sv _ _)
  · rw [extθ_sv, sv_inj] at e; subst e; exact mem_sfP.2 hs

open scoped Classical in
/-- The image coordinates of an interval under `θ ⋆ [0] ⋆ id`. -/
noncomputable def Mimg (a b : Fin (l + 1 + 1 + m + 1)) (M : Finset (Fin (l + 1 + 1 + m + 1))) :
    Finset (Fin (n + 1 + 1 + m + 1)) :=
  Finset.univ.filter fun k => (∃ s ∈ M, (joinHom m (ext θ)).toOrderHom s = k) ∧
    (joinHom m (ext θ)).toOrderHom a < k ∧ k < (joinHom m (ext θ)).toOrderHom b

lemma mem_Mimg {a b : Fin (l + 1 + 1 + m + 1)} {M : Finset (Fin (l + 1 + 1 + m + 1))} {k : Fin (n + 1 + 1 + m + 1)} :
    k ∈ Mimg θ a b M ↔ (∃ s ∈ M, (joinHom m (ext θ)).toOrderHom s = k) ∧
      (joinHom m (ext θ)).toOrderHom a < k ∧ k < (joinHom m (ext θ)).toOrderHom b := by
  classical
  unfold Mimg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma iadm_Mimg {a b : Fin (l + 1 + 1 + m + 1)} {M : Finset (Fin (l + 1 + 1 + m + 1))}
    (h : IAdm (join (⊤ : (Δ[l + 1] : SSet.{w}).Subcomplex) K) a b M) :
    IAdm (join (⊤ : (Δ[n + 1] : SSet.{w}).Subcomplex) K) ((joinHom m (ext θ)).toOrderHom a)
      ((joinHom m (ext θ)).toOrderHom b) (Mimg θ a b M) where
  le := (joinHom m (ext θ)).toOrderHom.monotone h.le
  btw k hk := ⟨(mem_Mimg θ).1 hk |>.2.1, (mem_Mimg θ).1 hk |>.2.2⟩
  face := by
    refine face_join_of' ?_
    refine le_trans ((stdSimplex.face_le_face_iff _ _).2 (sfP_sub_extθ θ _ _ fun k hk => ?_)) (face_of_face_join' h.face)
    rw [Finset.mem_image]
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact ⟨a, Finset.mem_insert_self _ _, rfl⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩
    · obtain ⟨⟨s, hs, e⟩, -⟩ := (mem_Mimg θ).1 hk
      exact ⟨s, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs), e⟩

end MapU

variable {O : Type u} [EnrichedCategory SSet.{v} O]
variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A P : O}
  {uA : (G K d A) _⦋0⦌} {vP : (G K d P) _⦋0⦌} {l n : ℕ} (θ : ⦋l⦌ ⟶ ⦋n⦌)

lemma φσ_map (σ : (RM uA vP).obj (op ⦋n⦌)) : φσ ((RM uA vP).map θ.op σ) = jMap K (ext θ) ≫ φσ σ := rfl

/-- **The interval maps of an operator image from the first vertex.** -/
theorem Sσ_map_gen (σ : (RM uA vP).obj (op ⦋n⦌)) (bl : Fin (l + 1 + 1 + m + 1)) (Ml : Finset (Fin (l + 1 + 1 + m + 1)))
    (hl : IAdm (LJ K l) (pv m 0) bl Ml) (bn : Fin (n + 1 + 1 + m + 1)) (hbn : (joinHom m (ext θ)).toOrderHom bl = bn)
    (Mn : Finset (Fin (n + 1 + 1 + m + 1))) (hn : IAdm (LJ K n) (pv m 0) bn Mn) {U : SimplexCategoryᵒᵖ}
    (γ : Fin (l + 1 + 1 + m + 1) → (Δ[1] : SSet.{v}).obj U) (γ'' : Fin (n + 1 + 1 + m + 1) → (Δ[1] : SSet.{v}).obj U)
    (H1 : Mimg θ (pv m 0) bl Ml ⊆ Mn)
    (H2 : (θ.toOrderHom 0).castSucc ≠ 0 → pv m (θ.toOrderHom 0).castSucc ∈ Mn)
    (H3 : (θ.toOrderHom 0).castSucc ≠ 0 → γ'' (pv m (θ.toOrderHom 0).castSucc) = CubeNerve.cst 1 U)
    (H4 : ∀ k ∈ Mn, pv m (θ.toOrderHom 0).castSucc < k → k ∉ Mimg θ (pv m 0) bl Ml → γ'' k = CubeNerve.cst 0 U)
    (H5 : ∀ k ∈ Mimg θ (pv m 0) bl Ml, ∀ t, iv (γ'' k) t = 1 ↔
      ∃ s ∈ Ml, (joinHom m (ext θ)).toOrderHom s = k ∧ iv (γ s) t = 1) :
    ∃ e : EnrichedCategory.Hom (V := SSet.{v}) (Xc K d A P n (pv m 0)) (Xc K d A P n bn) =
        EnrichedCategory.Hom (V := SSet.{v}) (Xc K d A P l (pv m 0)) (Xc K d A P l bl),
      ((Sσ ((RM uA vP).map θ.op σ)).Φ _ _ Ml hl).app U (gc γ Ml) =
      (eqToHom e).app U (((Sσ σ).Φ _ _ Mn hn).app U (gc γ'' Mn)) := by
  have h'' := iadm_Mimg θ hl
  have h''' : IAdm (LJ K n) (pv m (θ.toOrderHom 0).castSucc) bn (Mimg θ (pv m 0) bl Ml) := by
    rw [← extθ_zero θ, ← hbn]; exact h''
  have hP := Iv_pull (jMap_ι K (ext θ)) (φσ σ) (pv m 0) bl Ml hl (Mimg θ (pv m 0) bl Ml) h''
    (fun k => mem_Mimg θ) (gc γ Ml) (gc γ'' (Mimg θ (pv m 0) bl Ml)) (fun k hk t => by
      rw [show cv (gc γ'' (Mimg θ (pv m 0) bl Ml)) (crd k hk) = γ'' k from rfl, H5 k hk t]
      exact ⟨fun ⟨s, hs, e, h1⟩ => ⟨s, hs, e, h1⟩, fun ⟨s, hs, e, h1⟩ => ⟨s, hs, e, h1⟩⟩)
  have hF := Sσ_from0 σ (θ.toOrderHom 0).castSucc (Fin.castSucc_ne_last _) bn Mn _ hn h''' H1 H2 γ''
    (gc γ'' (Mimg θ (pv m 0) bl Ml)) H3 (fun k hk => rfl) H4
  refine ⟨?_, ?_⟩
  · refine homEq ?_ ?_
    · exact (Xc_zero (K := K) (d := d) (P := P) (n := n)).trans (Xc_zero (K := K) (d := d) (P := P) (n := l)).symm
    · exact ((ob_σ σ bn hn.vb).symm.trans ((ob_congr hbn.symm _ _).trans
        (ob_pullF (jMap_ι K (ext θ)) (φσ σ) bl hl.vb).symm)).trans (ob_σ ((RM uA vP).map θ.op σ) bl hl.vb)
  · have hP' : (Iv (LJ K l) (φσ ((RM uA vP).map θ.op σ)) _ _ Ml hl).app U (gc γ Ml) = _ := hP
    rw [Sσ_Φ_app, hF, Sσ_Φ_app, hP', Iv_ends (φσ σ) (extθ_zero θ) hbn _ h'' h''' _]
    refine (eqToHom_app_trans _ _ _).trans ?_
    refine Eq.trans ?_ ((congrArg _ (eqToHom_app_trans _ _ _)).trans (eqToHom_app_trans _ _ _)).symm
    exact eqToHom_app_trans _ _ _

/-! ### The operator law for the cube maps -/

section CoreNat

lemma extθ_last : (joinHom m (ext θ)).toOrderHom (pv m (Fin.last (l + 1))) = pv m (Fin.last (n + 1)) := by
  rw [extθ_pv, ext_apply_last]

lemma extθ_cs (i : Fin (l + 1)) : (joinHom m (ext θ)).toOrderHom (pv m i.castSucc) = pv m (θ.toOrderHom i).castSucc := by
  rw [extθ_pv, ext_apply_castSucc]

lemma extθ_eq_last {s' : Fin (l + 1 + 1)} (h : (ext θ).toOrderHom s' = Fin.last (n + 1)) : s' = Fin.last (l + 1) := by
  by_contra hs
  obtain ⟨s'', rfl⟩ := Fin.exists_castSucc_eq.2 hs
  rw [ext_apply_castSucc] at h
  exact Fin.castSucc_ne_last _ h

/-- **Prefix coordinates of an operator image** (the direct image normalized at `θ(0)`). -/
lemma mimg_pre {bl : Fin (l + 1 + 1 + m + 1)} {Ml : Finset (Fin (l + 1 + 1 + m + 1))} {i : Fin n}
    (hMl : ∀ j : Fin l, pv m j.succ.castSucc ∈ Ml)
    (hk : pv m (i.succ.castSucc : Fin (n + 1 + 1)) ∈ Mimg θ (pv m 0) bl Ml) {U : SimplexCategoryᵒᵖ}
    (z : (cube.{v} l).obj U) (a : (Δ[1] : SSet.{v}).obj U) (w : Fin (m + 1) → (Δ[1] : SSet.{v}).obj U) (t : Fin (U.unop.len + 1)) :
    iv ((Tθ θ).app U z i) t = 1 ↔ ∃ s ∈ Ml, (joinHom m (ext θ)).toOrderHom s = pv m i.succ.castSucc ∧
      iv (glo (zp z a) w s) t = 1 := by
  obtain ⟨-, hk1, -⟩ := (mem_Mimg θ).1 hk
  rw [extθ_zero, pv_lt_pv] at hk1
  rw [Tθ_iv θ z i hk1]
  constructor
  · rintro ⟨j, hj, h1⟩
    refine ⟨pv m j.succ.castSucc, hMl j, ?_, ?_⟩
    · rw [extθ_cs, hj]
    · rw [glo_pv, zp_pos]; exact h1
  · rintro ⟨s, -, e, h1⟩
    rcases vcases (m := m) s with ⟨s', rfl⟩ | ⟨j, rfl⟩
    · rw [extθ_pv, pv_inj] at e
      have hs' : s' ≠ Fin.last _ := fun e' => by
        rw [e', ext_apply_last] at e; exact Fin.castSucc_ne_last _ e.symm
      obtain ⟨s'', rfl⟩ := Fin.exists_castSucc_eq.2 hs'
      rw [ext_apply_castSucc] at e
      have e' := Fin.castSucc_injective _ e
      have hs0 : s'' ≠ 0 := by
        rintro rfl
        rw [e'] at hk1; exact lt_irrefl _ hk1
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hs0
      refine ⟨j, e', ?_⟩
      rw [glo_pv, zp_pos] at h1; exact h1
    · rw [extθ_sv] at e; exact absurd e.symm (pv_ne_sv _ _)

variable {θ}

/-- **The operator law for `ΓG`.** -/
theorem ΓG_map (σ : (RM uA vP).obj (op ⦋n⦌)) (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) (hB : Adm K t B)
    {U : SimplexCategoryᵒᵖ} (a : (Δ[1] : SSet.{v}).obj U) (z : (cube.{v} l).obj U) (c : (Cb.{v} B).obj U) :
    (ΓG ((RM uA vP).map θ.op σ) t B hB).app U (((a, z), c) : (((Δ[1] : SSet.{v}) ⊗ cube.{v} l) ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (ΓG σ t B hB).app U ((a, (Tθ θ).app U z), c) := by
  rw [ΓG_app, ΓG_app]
  have hmem : ∀ {k}, k ∈ Mimg θ (pv m 0) (sv (l + 1) t) (Mg l B) → ∀ j, k = sv (n + 1) j →
      sv (l + 1) j ∈ Mg l B := by
    rintro k hk j rfl
    obtain ⟨⟨s, hs, e⟩, -⟩ := (mem_Mimg θ).1 hk
    rcases vcases (m := m) s with ⟨i, rfl⟩ | ⟨j', rfl⟩
    · rw [extθ_pv] at e; exact absurd e (pv_ne_sv _ _)
    · rw [extθ_sv, sv_inj] at e; subst e; exact hs
  obtain ⟨e, hE⟩ := Sσ_map_gen θ σ (sv (l + 1) t) (Mg l B) (iadm_Mg hB) (sv (n + 1) t) (extθ_sv θ t) (Mg n B)
    (iadm_Mg hB) (glo (zp z a) (wext c)) (glo (zp ((Tθ θ).app U z) a) (wext c))
    (fun k hk => by
      refine mem_Mg.2 ⟨lt_of_le_of_lt ?_ ((mem_Mimg θ).1 hk).2.1, fun j ej => sv_mem_Mg.1 (hmem hk j ej)⟩
      rw [extθ_zero]; exact pv_le_pv.2 (Fin.zero_le _))
    (fun h0 => pv_mem_Mg h0)
    (fun h0 => by
      have h0' : θ.toOrderHom 0 ≠ 0 := fun e' => h0 (by rw [e']; rfl)
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 h0'
      rw [glo_pv, ← hi, zp_pos, Tθ_one θ z i (by rw [hi])])
    (fun k hk hk1 hk2 => by
      rcases vcases (m := m) k with ⟨w, rfl⟩ | ⟨j, rfl⟩
      · rw [glo_pv]
        by_cases hw : w = Fin.last _
        · subst hw
          refine absurd ((mem_Mimg θ).2 ⟨⟨_, pv_last_mem_Mg B, extθ_last θ⟩, ?_, ?_⟩) hk2
          · rw [extθ_zero]; exact hk1
          · rw [extθ_sv]; exact pv_lt_sv _ _
        · obtain ⟨w', rfl⟩ := Fin.exists_castSucc_eq.2 hw
          have hw0 : w' ≠ 0 := by
            rintro rfl; exact absurd (pv_lt_pv.1 hk1) (not_lt.2 (Fin.zero_le _))
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hw0
          rw [zp_pos]
          refine Tθ_zero θ z i (pv_lt_pv.1 hk1) fun j hj => hk2 ((mem_Mimg θ).2
            ⟨⟨pv m j.succ.castSucc, pv_mem_Mg (succ_castSucc_ne_zero j), by rw [extθ_cs, hj]⟩, ?_, ?_⟩)
          · rw [extθ_zero]; exact hk1
          · rw [extθ_sv]; exact pv_lt_sv _ _
      · have hj : j ∈ B := sv_mem_Mg.1 hk
        refine absurd ((mem_Mimg θ).2 ⟨⟨sv (l + 1) j, sv_mem_Mg.2 hj, extθ_sv θ j⟩, ?_, ?_⟩) hk2
        · rw [extθ_zero]; exact pv_lt_sv _ _
        · rw [extθ_sv]; exact sv_lt_sv.2 (hB.lt j hj))
    (fun k hk t' => by
      rcases vcases (m := m) k with ⟨w, rfl⟩ | ⟨j, rfl⟩
      · rw [glo_pv]
        by_cases hw : w = Fin.last _
        · subst hw
          rw [zp_last]
          constructor
          · intro h1; exact ⟨_, pv_last_mem_Mg B, extθ_last θ, by rw [glo_pv, zp_last]; exact h1⟩
          · rintro ⟨s, -, es, h1⟩
            rcases vcases (m := m) s with ⟨s', rfl⟩ | ⟨j, rfl⟩
            · rw [extθ_pv, pv_inj] at es
              rw [extθ_eq_last θ es, glo_pv, zp_last] at h1; exact h1
            · rw [extθ_sv] at es; exact absurd es.symm (pv_ne_sv _ _)
        · obtain ⟨w', rfl⟩ := Fin.exists_castSucc_eq.2 hw
          have hw0 : w' ≠ 0 := by
            rintro rfl
            have := ((mem_Mimg θ).1 hk).2.1
            rw [extθ_zero, pv_lt_pv] at this
            exact absurd this (not_lt.2 (Fin.zero_le _))
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hw0
          rw [zp_pos]
          exact mimg_pre θ (fun j => pv_mem_Mg (succ_castSucc_ne_zero j)) hk z a (wext c) t'
      · rw [glo_sv]
        constructor
        · intro h1; exact ⟨_, hmem hk j rfl, extθ_sv θ j, by rw [glo_sv]; exact h1⟩
        · rintro ⟨s, -, es, h1⟩
          rcases vcases (m := m) s with ⟨s', rfl⟩ | ⟨j', rfl⟩
          · rw [extθ_pv] at es; exact absurd es (pv_ne_sv _ _)
          · rw [extθ_sv, sv_inj] at es; subst es; rw [glo_sv] at h1; exact h1)
  rw [hE]
  exact (eqToHom_app_trans _ _ _).trans (eqToHom_app_congr _ _ rfl)

end CoreNat

/-- **The operator law for `ΓF`.** -/
theorem ΓF_map (σ : (RM uA vP).obj (op ⦋n⦌)) {U : SimplexCategoryᵒᵖ} (z : (cube.{v} l).obj U) :
    (ΓF ((RM uA vP).map θ.op σ)).app U z = (ΓF σ).app U ((Tθ θ).app U z) := by
  rw [ΓF_app, ΓF_app]
  obtain ⟨e, hE⟩ := Sσ_map_gen θ σ (pv m (Fin.last (l + 1))) (Mp l m) iadm_Mp (pv m (Fin.last (n + 1))) (extθ_last θ)
    (Mp n m) iadm_Mp (glo (zp z (CubeNerve.cst 0 U)) (fun _ => CubeNerve.cst 0 U))
    (glo (zp ((Tθ θ).app U z) (CubeNerve.cst 0 U)) (fun _ => CubeNerve.cst 0 U))
    (fun k hk => by
      obtain ⟨-, hk1, hk2⟩ := (mem_Mimg θ).1 hk
      refine mem_Mp.2 ⟨lt_of_le_of_lt ?_ hk1, by rw [extθ_last] at hk2; exact hk2⟩
      rw [extθ_zero]; exact pv_le_pv.2 (Fin.zero_le _))
    (fun h0 => mem_Mp.2 ⟨pv_lt_pv.2 (Fin.pos_iff_ne_zero.2 h0), pv_lt_pv.2 (Fin.castSucc_lt_last _)⟩)
    (fun h0 => by
      have h0' : θ.toOrderHom 0 ≠ 0 := fun e' => h0 (by rw [e']; rfl)
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 h0'
      rw [glo_pv, ← hi, zp_pos, Tθ_one θ z i (by rw [hi])])
    (fun k hk hk1 hk2 => by
      obtain ⟨-, hkl⟩ := mem_Mp.1 hk
      obtain ⟨w, rfl, -⟩ := le_pv_iff hkl.le
      have hw : w ≠ Fin.last _ := fun e' => by subst e'; exact lt_irrefl _ hkl
      obtain ⟨w', rfl⟩ := Fin.exists_castSucc_eq.2 hw
      have hw0 : w' ≠ 0 := by
        rintro rfl; exact absurd (pv_lt_pv.1 hk1) (not_lt.2 (Fin.zero_le _))
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hw0
      rw [glo_pv, zp_pos]
      refine Tθ_zero θ z i (pv_lt_pv.1 hk1) fun j hj => hk2 ((mem_Mimg θ).2
        ⟨⟨pv m j.succ.castSucc, prefix_mem_Mp j, by rw [extθ_cs, hj]⟩, ?_, ?_⟩)
      · rw [extθ_zero]; exact hk1
      · rw [extθ_last]; exact pv_lt_pv.2 (Fin.castSucc_lt_last _))
    (fun k hk t' => by
      obtain ⟨-, hk1, hk2⟩ := (mem_Mimg θ).1 hk
      rw [extθ_last] at hk2
      obtain ⟨w, rfl, -⟩ := le_pv_iff hk2.le
      have hw : w ≠ Fin.last _ := fun e' => by subst e'; exact lt_irrefl _ hk2
      obtain ⟨w', rfl⟩ := Fin.exists_castSucc_eq.2 hw
      have hw0 : w' ≠ 0 := by
        rintro rfl
        rw [extθ_zero, pv_lt_pv] at hk1
        exact absurd hk1 (not_lt.2 (Fin.zero_le _))
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hw0
      rw [glo_pv, zp_pos]
      exact mimg_pre θ prefix_mem_Mp hk z _ _ t')
  rw [hE]
  exact (eqToHom_app_trans _ _ _).trans (eqToHom_app_congr _ _ rfl)

/-! ### The identification is simplicial -/

lemma nfU_fσ (σ : (RM uA vP).obj (op ⦋n⦌)) : nfU.{v} n ≫ fσ σ = ΓF σ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => fσ_nf σ z)

lemma ofFam_pull {X : O} {Y Y' : SSet.{v}} (φ : Y' ⟶ Y) (g : Fam K d X Y) (hg : IsCone g) :
    φ ≫ ofFam g hg = ofFam (g.pull φ) (hg.pull φ) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => G_ext ?_)
  change g.pull (yonedaEquiv.symm (φ.app U y)) = (g.pull φ).pull (yonedaEquiv.symm y)
  rw [← Fam.pull_comp, ← SSet.yonedaEquiv_symm_comp]

lemma ofFam_congr {X : O} {Y : SSet.{v}} {g g' : Fam K d X Y} (e : g = g') (hg : IsCone g) (hg' : IsCone g') :
    ofFam g hg = ofFam g' hg' := by subst e; rfl

lemma gσ_map (σ : (RM uA vP).obj (op ⦋n⦌)) :
    gσ ((RM uA vP).map θ.op σ) = (gσ σ).pull ((Δ[1] : SSet.{v}) ◁ flagMap (labU.{v} θ)) := by
  funext t B h
  refine descNF_ext fun U a z c => ?_
  refine (gσ_nf _ t B h a z c).trans ((ΓG_map (θ := θ) σ t B h a z c).trans ?_)
  refine (gσ_nf σ t B h a ((Tθ θ).app U z) c).symm.trans ?_
  exact congrArg (fun F : (SpU.{v} n).obj U => (gσ σ t B h).app U (((a, F), c) :
    (((Δ[1] : SSet.{v}) ⊗ SpU.{v} n) ⊗ Cb.{v} B : SSet.{v}).obj U)) (nf_Tθ θ z)

/-- **The operator law**: `Φσ (θ^* σ) = (direct image of θ)^* (Φσ σ)`. -/
theorem Φσ_map (σ : (RM uA vP).obj (op ⦋n⦌)) :
    Φσ ((RM uA vP).map θ.op σ) = flagMap (labU.{v} θ) ≫ Φσ σ := by
  refine pb_hom_ext ?_ ?_
  · rw [Φσ, pbLift_πV, Category.assoc, Φσ, pbLift_πV]
    apply nfU_ext
    rw [nfU_fσ, ← Category.assoc, nfU_flagMap, Category.assoc, Category.assoc, Category.assoc, nfU_fσ]
    exact NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z => ΓF_map (θ := θ) σ z)
  · rw [Φσ, pbLift_πL, Category.assoc, Φσ, pbLift_πL, lamσ, lamσ, PW.curryM_comp, Gσ, Gσ, ofFam_pull]
    congr 1
    exact ofFam_congr (gσ_map θ σ) _ _

end SufComma

end StableAdams.SectionedFibrationClassification
