module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.CubicalHornPieces
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.FaceRestriction

@[expose] public section

/-!
# Horns in the coherent nerve: interval maps of arbitrary horns

For any horn `Λ^k[m] → N_hc C` (`m ≥ 2`, `k` arbitrary), an interval `[a, b]` contained in an
included face `δ_j` (`j ≠ k`) has a canonical interval map, independent of the face; these satisfy
the composition and identity laws, are read off in any included face, and their positive-face
composites agree with each other and with the included faces.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentHorn

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

section Horn

variable {n : ℕ} {k : Fin (n + 3)} (h : (horn.{max u v} (n + 2) k : SSet.{max u v}) ⟶ hcNerve.{v, u} O)
  (hv : ∀ a : Fin (n + 3), Adm k (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a))

/-- The interval `[a, b]` lies in an included face. -/
def Cont (k a b : Fin (n + 3)) : Prop := ∃ j : Fin (n + 3), j ≠ k ∧ ¬ (a < j ∧ j < b) ∧ a ≠ j ∧ b ≠ j

/-- The chosen included face. -/
noncomputable def jc {a b : Fin (n + 3)} (hc : Cont k a b) : Fin (n + 3) := hc.choose

lemma jc_ne_k {a b : Fin (n + 3)} (hc : Cont k a b) : jc hc ≠ k := hc.choose_spec.1
lemma jc_not_inside {a b : Fin (n + 3)} (hc : Cont k a b) : ¬ (a < jc hc ∧ jc hc < b) := hc.choose_spec.2.1
lemma ne_jc_left {a b : Fin (n + 3)} (hc : Cont k a b) : a ≠ jc hc := hc.choose_spec.2.2.1
lemma ne_jc_right {a b : Fin (n + 3)} (hc : Cont k a b) : b ≠ jc hc := hc.choose_spec.2.2.2

lemma cont_left {a c b : Fin (n + 3)} (h₁ : a ≤ c) (h₂ : c ≤ b) (hc : Cont k a b) : Cont k a c := by
  obtain ⟨j, hj, hin, ha, hb⟩ := hc
  refine ⟨j, hj, fun hh => hin ⟨hh.1, lt_of_lt_of_le hh.2 h₂⟩, ha, ?_⟩
  rintro rfl
  rcases h₁.lt_or_eq with h₁ | h₁
  · rcases h₂.lt_or_eq with h₂ | h₂
    · exact hin ⟨h₁, h₂⟩
    · exact hb h₂.symm
  · exact ha h₁

lemma cont_right {a c b : Fin (n + 3)} (h₁ : a ≤ c) (h₂ : c ≤ b) (hc : Cont k a b) : Cont k c b := by
  obtain ⟨j, hj, hin, ha, hb⟩ := hc
  refine ⟨j, hj, fun hh => hin ⟨lt_of_le_of_lt h₁ hh.1, hh.2⟩, ?_, hb⟩
  rintro rfl
  rcases h₁.lt_or_eq with h₁ | h₁
  · rcases h₂.lt_or_eq with h₂ | h₂
    · exact hin ⟨h₁, h₂⟩
    · exact hb h₂.symm
  · exact ha h₁

/-- **The canonical interval map** of an interval contained in an included face. -/
noncomputable def fPc (a b : Fin (n + 3)) (hab : a ≤ b) (hc : Cont k a b) :
    Cube (Int (ULift.up.{v} a) (ULift.up b)) ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h hv a) (xo h hv b) :=
  canG h hv (SimplexCategory.δ (jc hc)) (adm_δ _ (jc_ne_k hc)) (strictMono_δ _) a b
    (pre (jc hc) a (ne_jc_left hc)) (pre (jc hc) b (ne_jc_right hc)) (pre_spec _ _ _) (pre_spec _ _ _)
    (pre_le _ _ _ _ _ hab)

lemma fPc_eq (a b : Fin (n + 3)) (hab : a ≤ b) (hc : Cont k a b) (j : Fin (n + 3)) (hj : j ≠ k)
    (hjin : ¬ (a < j ∧ j < b)) (a' b' : Fin (n + 2)) (ha : j.succAbove a' = a) (hb : j.succAbove b' = b)
    (hab' : a' ≤ b') :
    fPc h hv a b hab hc = canG h hv (SimplexCategory.δ j) (adm_δ j hj) (strictMono_δ j) a b a' b' ha hb hab' :=
  canG_face_indep h hv _ _ (jc_ne_k hc) hj a b (jc_not_inside hc) hjin _ _ a' b' _ _ ha hb _ hab'

lemma fPc_id (a : Fin (n + 3)) (hc : Cont k a a) : fPc h hv a a le_rfl hc = toUnit _ ≫ eId SSet.{v} (xo h hv a) :=
  canG_id h hv _ _ _ a _ _

lemma fPc_comp (a c b : Fin (n + 3)) (h₁ : a ≤ c) (h₂ : c ≤ b) (hc : Cont k a b) :
    glue (ULift.up.{v} a) (ULift.up c) (ULift.up b) ≫ fPc h hv a b (h₁.trans h₂) hc =
      (fPc h hv a c h₁ (cont_left h₁ h₂ hc) ⊗ₘ fPc h hv c b h₂ (cont_right h₁ h₂ hc)) ≫
        eComp SSet.{v} (xo h hv a) (xo h hv c) (xo h hv b) := by
  have hcj : c ≠ jc hc := ne_jc_right (cont_left h₁ h₂ hc) |> fun _ => by
    intro e
    rcases h₁.lt_or_eq with h₁' | h₁'
    · rcases h₂.lt_or_eq with h₂' | h₂'
      · exact jc_not_inside hc ⟨e ▸ h₁', e ▸ h₂'⟩
      · exact ne_jc_right hc (h₂'.symm.trans e)
    · exact ne_jc_left hc (h₁'.trans e)
  rw [fPc_eq h hv a c h₁ (cont_left h₁ h₂ hc) (jc hc) (jc_ne_k hc)
      (fun hh => jc_not_inside hc ⟨hh.1, lt_of_lt_of_le hh.2 h₂⟩) (pre (jc hc) a (ne_jc_left hc)) (pre (jc hc) c hcj)
      (pre_spec _ _ _) (pre_spec _ _ _) (pre_le _ _ _ _ _ h₁),
    fPc_eq h hv c b h₂ (cont_right h₁ h₂ hc) (jc hc) (jc_ne_k hc)
      (fun hh => jc_not_inside hc ⟨lt_of_le_of_lt h₁ hh.1, hh.2⟩) (pre (jc hc) c hcj) (pre (jc hc) b (ne_jc_right hc))
      (pre_spec _ _ _) (pre_spec _ _ _) (pre_le _ _ _ _ _ h₂)]
  exact canG_comp h hv _ _ _ a c b _ _ _ (pre_spec _ _ _) (pre_spec _ _ _) (pre_spec _ _ _)
    (pre_le _ _ _ _ _ h₁) (pre_le _ _ _ _ _ h₂)

lemma fPc_glue_app (a c b : Fin (n + 3)) (h₁ : a ≤ c) (h₂ : c ≤ b) (hc : Cont k a b) {U : SimplexCategoryᵒᵖ}
    (y : (Cube (Int (ULift.up.{v} a) (ULift.up c))).obj U) (z : (Cube (Int (ULift.up.{v} c) (ULift.up b))).obj U) :
    (fPc h hv a b (h₁.trans h₂) hc).app U ((glue (ULift.up.{v} a) (ULift.up c) (ULift.up b)).app U
      ((y, z) : (Cube (Int (ULift.up.{v} a) (ULift.up c)) ⊗ Cube (Int (ULift.up.{v} c) (ULift.up b)) : SSet.{v}).obj U)) =
      (eComp SSet.{v} (xo h hv a) (xo h hv c) (xo h hv b)).app U
        ((fPc h hv a c h₁ (cont_left h₁ h₂ hc)).app U y, (fPc h hv c b h₂ (cont_right h₁ h₂ hc)).app U z) := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (fPc_comp h hv a c b h₁ h₂ hc) U)
    ((y, z) : (Cube (Int (ULift.up.{v} a) (ULift.up c)) ⊗ Cube (Int (ULift.up.{v} c) (ULift.up b)) : SSet.{v}).obj U)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, tensorHom_app_apply] at e
  exact e

/-- A canonical interval map, on a cube point vanishing at an included face `w` (if interior), is the
cube map of that face. -/
lemma fPc_read (w : Fin (n + 3)) (hw : w ≠ k) (a' b' : Fin (n + 2)) (hab' : a' ≤ b')
    (hc : Cont k (w.succAbove a') (w.succAbove b')) {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int (ULift.up.{v} (w.succAbove a')) (ULift.up (w.succAbove b')))).obj U)
    (hx : ∀ hh : w.succAbove a' < w ∧ w < w.succAbove b', cv x ⟨ULift.up w, hh.1, hh.2⟩ = cst 0 U) :
    (fPc h hv (w.succAbove a') (w.succAbove b') ((Fin.strictMono_succAbove w).monotone hab') hc).app U x =
      (cf h hv (SimplexCategory.δ w) (adm_δ w hw) ⟨ULift.up a'⟩ ⟨ULift.up b'⟩ hab').app U
        ((rd (SimplexCategory.δ w) (strictMono_δ w) _ _ a' b' rfl rfl).app U x) := by
  by_cases hin : w.succAbove a' < w ∧ w < w.succAbove b'
  · have hxd := dir_rd_of_vanish (SimplexCategory.δ w) (strictMono_δ w) a' b' hab' x (fun s hs => by
      have : s.1.down = w := by
        by_contra hne
        obtain ⟨s'', hs''⟩ := Fin.exists_succAbove_eq hne
        exact hs s'' hs''
      have e : s = ⟨ULift.up w, hin.1, hin.2⟩ := Subtype.ext (ULift.ext this)
      rw [e]; exact hx hin)
    have hmab := (Fin.strictMono_succAbove w).monotone hab'
    have hfd := face_dir h hv w (jc hc) hw (jc_ne_k hc) a' b' hab' (jc_not_inside hc) _ _
      (pre_spec _ _ (ne_jc_left hc)) (pre_spec _ _ (ne_jc_right hc)) (pre_le _ _ _ _ _ hmab)
    conv_lhs => rw [← hxd]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hfd U) _
  · rw [fPc_eq h hv _ _ _ hc w hw hin a' b' rfl rfl hab']
    rfl

/-- The composite on the positive face `t_c = 1`. -/
noncomputable def Mpc (a c b : Fin (n + 3)) (h₁ : a < c) (h₂ : c < b) (hc₁ : Cont k a c) (hc₂ : Cont k c b) :
    Cube (Int (ULift.up.{v} a) (ULift.up b)) ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h hv a) (xo h hv b) :=
  lift (rdL _ _ _ (show ULift.up.{v} c < ULift.up b from h₂)) (rdR _ _ _ (show ULift.up.{v} a < ULift.up c from h₁)) ≫
    (fPc h hv a c h₁.le hc₁ ⊗ₘ fPc h hv c b h₂.le hc₂) ≫ eComp SSet.{v} (xo h hv a) (xo h hv c) (xo h hv b)

lemma Mpc_app (a c b : Fin (n + 3)) (h₁ : a < c) (h₂ : c < b) (hc₁ : Cont k a c) (hc₂ : Cont k c b)
    {U : SimplexCategoryᵒᵖ} (x : (Cube (Int (ULift.up.{v} a) (ULift.up b))).obj U) :
    (Mpc h hv a c b h₁ h₂ hc₁ hc₂).app U x =
      (eComp SSet.{v} (xo h hv a) (xo h hv c) (xo h hv b)).app U
        ((fPc h hv a c h₁.le hc₁).app U ((rdL _ _ _ (show ULift.up.{v} c < ULift.up b from h₂)).app U x),
          (fPc h hv c b h₂.le hc₂).app U ((rdR _ _ _ (show ULift.up.{v} a < ULift.up c from h₁)).app U x)) := rfl

lemma Mpc_agree (a c c' b : Fin (n + 3)) (h₁ : a < c) (h₁₂ : c < c') (h₂ : c' < b) (hc₁ : Cont k a c)
    (hc₂ : Cont k c b) (hc₁' : Cont k a c') (hc₂' : Cont k c' b) {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int (ULift.up.{v} a) (ULift.up b))).obj U) (hx : cv x ⟨ULift.up c, h₁, lt_trans h₁₂ h₂⟩ = cst 1 U)
    (hx' : cv x ⟨ULift.up c', lt_trans h₁ h₁₂, h₂⟩ = cst 1 U) :
    (Mpc h hv a c b h₁ (lt_trans h₁₂ h₂) hc₁ hc₂).app U x = (Mpc h hv a c' b (lt_trans h₁ h₁₂) h₂ hc₁' hc₂').app U x := by
  rw [Mpc_app, Mpc_app]
  have e1 := fPc_glue_app h hv c c' b h₁₂.le h₂.le hc₂
    ((rdL _ _ _ (show ULift.up.{v} c' < ULift.up b from h₂)).app U
      ((rdR _ _ _ (show ULift.up.{v} a < ULift.up c from h₁)).app U x))
    ((rdR _ _ _ (show ULift.up.{v} c < ULift.up c' from h₁₂)).app U
      ((rdR _ _ _ (show ULift.up.{v} a < ULift.up c from h₁)).app U x))
  rw [glue_split _ _ _ (show ULift.up.{v} c < ULift.up c' from h₁₂) (show ULift.up.{v} c' < ULift.up b from h₂) _ hx'] at e1
  have e2 := fPc_glue_app h hv a c c' h₁.le h₁₂.le hc₁'
    ((rdL _ _ _ (show ULift.up.{v} c < ULift.up c' from h₁₂)).app U
      ((rdL _ _ _ (show ULift.up.{v} c' < ULift.up b from h₂)).app U x))
    ((rdR _ _ _ (show ULift.up.{v} a < ULift.up c from h₁)).app U
      ((rdL _ _ _ (show ULift.up.{v} c' < ULift.up b from h₂)).app U x))
  rw [glue_split _ _ _ (show ULift.up.{v} a < ULift.up c from h₁) (show ULift.up.{v} c < ULift.up c' from h₁₂) _ hx] at e2
  rw [e1, e2, comp_assoc_app]
  rfl

lemma Mpc_canG_agree (w : Fin (n + 3)) (hw : w ≠ k) (a' c' b' : Fin (n + 2)) (h₁ : a' < c') (h₂ : c' < b')
    (hc₁ : Cont k (w.succAbove a') (w.succAbove c')) (hc₂ : Cont k (w.succAbove c') (w.succAbove b'))
    {U : SimplexCategoryᵒᵖ} (x : (Cube (Int (ULift.up.{v} (w.succAbove a')) (ULift.up (w.succAbove b')))).obj U)
    (hxc : cv x ⟨ULift.up (w.succAbove c'), Fin.strictMono_succAbove w h₁, Fin.strictMono_succAbove w h₂⟩ = cst 1 U)
    (hxw : ∀ hh : w.succAbove a' < w ∧ w < w.succAbove b', cv x ⟨ULift.up w, hh.1, hh.2⟩ = cst 0 U) :
    (Mpc h hv (w.succAbove a') (w.succAbove c') (w.succAbove b') (Fin.strictMono_succAbove w h₁)
      (Fin.strictMono_succAbove w h₂) hc₁ hc₂).app U x =
      (canG h hv (SimplexCategory.δ w) (adm_δ w hw) (strictMono_δ w) (w.succAbove a') (w.succAbove b') a' b'
        rfl rfl (h₁.le.trans h₂.le)).app U x := by
  rw [Mpc_app]
  have hL := fPc_read h hv w hw a' c' h₁.le hc₁
    ((rdL _ _ _ (show ULift.up.{v} (w.succAbove c') < ULift.up (w.succAbove b') from Fin.strictMono_succAbove w h₂)).app U x)
    (fun hh => hxw ⟨hh.1, lt_trans hh.2 (Fin.strictMono_succAbove w h₂)⟩)
  have hR := fPc_read h hv w hw c' b' h₂.le hc₂
    ((rdR _ _ _ (show ULift.up.{v} (w.succAbove a') < ULift.up (w.succAbove c') from Fin.strictMono_succAbove w h₁)).app U x)
    (fun hh => hxw ⟨lt_trans (Fin.strictMono_succAbove w h₁) hh.1, hh.2⟩)
  rw [hL, hR]
  have hy : cv ((rd (SimplexCategory.δ w) (strictMono_δ w) _ _ a' b' rfl rfl).app U x)
      ⟨ULift.up c', h₁, h₂⟩ = cst 1 U := hxc
  have e := cf_glue_app h hv (SimplexCategory.δ w) (adm_δ w hw) a' c' b' h₁.le h₂.le
    ((rdL _ _ _ (show ULift.up.{v} c' < ULift.up b' from h₂)).app U
      ((rd (SimplexCategory.δ w) (strictMono_δ w) _ _ a' b' rfl rfl).app U x))
    ((rdR _ _ _ (show ULift.up.{v} a' < ULift.up c' from h₁)).app U
      ((rd (SimplexCategory.δ w) (strictMono_δ w) _ _ a' b' rfl rfl).app U x))
  rw [glue_split _ _ _ (show ULift.up.{v} a' < ULift.up c' from h₁) (show ULift.up.{v} c' < ULift.up b' from h₂) _ hy] at e
  change _ = (cf h hv (SimplexCategory.δ w) (adm_δ w hw) ⟨ULift.up a'⟩ ⟨ULift.up b'⟩ (h₁.le.trans h₂.le)).app U
    ((rd (SimplexCategory.δ w) (strictMono_δ w) _ _ a' b' rfl rfl).app U x)
  rw [e]
  rfl

lemma Mpc_canG_agree' (a c b : Fin (n + 3)) (w : Fin (n + 3)) (hw : w ≠ k) (a' c' b' : Fin (n + 2))
    (ha : w.succAbove a' = a) (hc : w.succAbove c' = c) (hb : w.succAbove b' = b) (h₁ : a' < c') (h₂ : c' < b')
    (hac : a < c) (hcb : c < b) (hc₁ : Cont k a c) (hc₂ : Cont k c b) (hab' : a' ≤ b') {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int (ULift.up.{v} a) (ULift.up b))).obj U) (hxc : cv x ⟨ULift.up c, hac, hcb⟩ = cst 1 U)
    (hxw : ∀ hh : a < w ∧ w < b, cv x ⟨ULift.up w, hh.1, hh.2⟩ = cst 0 U) :
    (Mpc h hv a c b hac hcb hc₁ hc₂).app U x =
      (canG h hv (SimplexCategory.δ w) (adm_δ w hw) (strictMono_δ w) a b a' b' ha hb hab').app U x := by
  subst ha hc hb
  exact Mpc_canG_agree h hv w hw a' c' b' h₁ h₂ hc₁ hc₂ x hxc hxw

end Horn

end CoherentHorn

end StableAdams.SectionedFibrationClassification
