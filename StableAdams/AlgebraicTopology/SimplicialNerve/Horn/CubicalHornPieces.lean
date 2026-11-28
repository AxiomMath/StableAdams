module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.ProperIntervalMap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.FaceRestriction

@[expose] public section

/-!
# Horns in the coherent nerve: the pieces of the cubical horn

On the positive face `t_c = 1` the prescribed value is the composite of the proper interval maps; on
the negative face `t_w = 0` (`w ≠ k`) it is the cube map of the included face `δ_w`. These agree on all
intersections.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CubeNerve

universe v

open SSet

/-- Reading the coordinates in the image of a strictly monotone map. -/
def rd {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (hθ : StrictMono θ.toOrderHom) (a b : Fin (q + 1)) (a' b' : Fin (p + 1))
    (ha : θ.toOrderHom a' = a) (hb : θ.toOrderHom b' = b) :
    Cube (Int (ULift.up.{v} a) (ULift.up b)) ⟶ Cube (Int (ULift.up.{v} a') (ULift.up b')) where
  app U := ↾fun x => mkC fun s => cv x ⟨ULift.up (θ.toOrderHom s.1.down),
    by have := hθ s.2.1; rw [ha] at this; exact this, by have := hθ s.2.2; rw [hb] at this; exact this⟩
  naturality _ _ _ := rfl

/-- **A cube point vanishing outside the image is a direct image.** -/
lemma dir_rd_of_vanish {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (hθ : StrictMono θ.toOrderHom) (a' b' : Fin (p + 1))
    (hab : a' ≤ b') {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int (ULift.up.{v} (θ.toOrderHom a')) (ULift.up (θ.toOrderHom b')))).obj U)
    (hx : ∀ s : Int (ULift.up.{v} (θ.toOrderHom a')) (ULift.up (θ.toOrderHom b')),
      (∀ s'', θ.toOrderHom s'' ≠ s.1.down) → cv x s = cst 0 U) :
    (dir θ.toOrderHom.uliftMap ⟨ULift.up a'⟩ ⟨ULift.up b'⟩ hab).app U
      ((rd θ hθ (θ.toOrderHom a') (θ.toOrderHom b') a' b' rfl rfl).app U x) = x := by
  change cv _ = cv x
  funext s
  by_cases hs : ∃ s'', θ.toOrderHom s'' = s.1.down
  · obtain ⟨s'', hs''⟩ := hs
    have h1 : a' < s'' := hθ.lt_iff_lt.1 (by rw [hs'']; exact s.2.1)
    have h2 : s'' < b' := hθ.lt_iff_lt.1 (by rw [hs'']; exact s.2.2)
    rw [dir_val_of_injective θ.toOrderHom.uliftMap (fun x y e => ULift.ext (hθ.injective (congrArg ULift.down e)))
      ⟨ULift.up a'⟩ ⟨ULift.up b'⟩ hab _ ⟨ULift.up s'', h1, h2⟩ s (by change ULift.up (θ.toOrderHom s'') = s.1; rw [hs''])]
    change cv x _ = cv x s
    congr 1
    exact Subtype.ext (by change ULift.up (θ.toOrderHom s'') = s.1; rw [hs''])
  · push Not at hs
    rw [dir_val_notMem θ.toOrderHom.uliftMap ⟨ULift.up a'⟩ ⟨ULift.up b'⟩ hab _ s
      (fun (t : ULift.{v} (Fin (p + 1))) e => hs t.down (congrArg ULift.down e)), hx s hs]

/-! ### Readers -/

section Readers

variable {J : Type v} [LinearOrder J]

/-- The left part `x|_{(a, c)}` of a cube point on `(a, b)`. -/
def rdL (a c b : J) (h₂ : c < b) : Cube (Int a b) ⟶ Cube (Int a c) where
  app U := ↾fun x => mkC fun w => cv x ⟨w.1, w.2.1, lt_trans w.2.2 h₂⟩
  naturality _ _ _ := rfl

/-- The right part `x|_{(c, b)}`. -/
def rdR (a c b : J) (h₁ : a < c) : Cube (Int a b) ⟶ Cube (Int c b) where
  app U := ↾fun x => mkC fun w => cv x ⟨w.1, lt_trans h₁ w.2.1, w.2.2⟩
  naturality _ _ _ := rfl

lemma glue_split (a c b : J) (h₁ : a < c) (h₂ : c < b) {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int a b)).obj U) (hx : cv x ⟨c, h₁, h₂⟩ = cst 1 U) :
    (glue a c b).app U (((rdL a c b h₂).app U x, (rdR a c b h₁).app U x) : (Cube (Int a c) ⊗ Cube (Int c b) : SSet.{v}).obj U) =
      x := by
  change cv _ = cv x
  funext w
  change (if h : w.1 < c then _ else if h' : c < w.1 then _ else cst 1 U) = cv x w
  split_ifs with h1 h2
  · rfl
  · rfl
  · have e : w = ⟨c, h₁, h₂⟩ := Subtype.ext (le_antisymm (not_lt.1 h2) (not_lt.1 h1))
    rw [e]; exact hx.symm

end Readers

end CubeNerve

namespace CoherentHorn

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

lemma comp_assoc_app {a b c d : O} {U : SimplexCategoryᵒᵖ} (f : (EnrichedCategory.Hom (V := SSet.{v}) a b).obj U)
    (g : (EnrichedCategory.Hom (V := SSet.{v}) b c).obj U) (k : (EnrichedCategory.Hom (V := SSet.{v}) c d).obj U) :
    (eComp SSet.{v} a c d).app U ((eComp SSet.{v} a b c).app U (f, g), k) =
      (eComp SSet.{v} a b d).app U (f, (eComp SSet.{v} b c d).app U (g, k)) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (e_assoc SSet.{v} a b c d) U)
    ((f, (g, k)) : ((EnrichedCategory.Hom (V := SSet.{v}) a b) ⊗ ((EnrichedCategory.Hom (V := SSet.{v}) b c) ⊗
      (EnrichedCategory.Hom (V := SSet.{v}) c d)) : SSet.{v}).obj U)

section Horn

variable {n : ℕ} {k : Fin (n + 3)} (h : (horn.{max u v} (n + 2) k : SSet.{max u v}) ⟶ hcNerve.{v, u} O)
  (hk0 : 0 < k) (hkm : k < Fin.last (n + 2))
  (hv : ∀ a : Fin (n + 3), Adm k (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a))

lemma fP_glue_app (a c b : Fin (n + 3)) (h₁ : a ≤ c) (h₂ : c ≤ b) (hp : Proper a b) {U : SimplexCategoryᵒᵖ}
    (y : (Cube (Int (ULift.up.{v} a) (ULift.up c))).obj U) (z : (Cube (Int (ULift.up.{v} c) (ULift.up b))).obj U) :
    (fP h hk0 hkm a b (h₁.trans h₂) hp).app U ((glue (ULift.up.{v} a) (ULift.up c) (ULift.up b)).app U
      ((y, z) : (Cube (Int (ULift.up.{v} a) (ULift.up c)) ⊗ Cube (Int (ULift.up.{v} c) (ULift.up b)) : SSet.{v}).obj U)) =
      (eComp SSet.{v} (xo h (adm_const hk0 hkm) a) (xo h (adm_const hk0 hkm) c) (xo h (adm_const hk0 hkm) b)).app U
        ((fP h hk0 hkm a c h₁ (proper_left h₂ hp)).app U y,
        (fP h hk0 hkm c b h₂ (proper_right h₁ hp)).app U z) :=
  by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (fP_comp h hk0 hkm a c b h₁ h₂ hp) U)
    ((y, z) : (Cube (Int (ULift.up.{v} a) (ULift.up c)) ⊗ Cube (Int (ULift.up.{v} c) (ULift.up b)) : SSet.{v}).obj U)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, tensorHom_app_apply] at e
  exact e

lemma cf_glue_app {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) (a' c' b' : Fin (q + 1)) (h₁ : a' ≤ c') (h₂ : c' ≤ b')
    {U : SimplexCategoryᵒᵖ} (y : (Cube (Int (ULift.up.{v} a') (ULift.up c'))).obj U)
    (z : (Cube (Int (ULift.up.{v} c') (ULift.up b'))).obj U) :
    (cf h hv φ hφ ⟨ULift.up a'⟩ ⟨ULift.up b'⟩ (h₁.trans h₂)).app U
      ((glue (ULift.up.{v} a') (ULift.up c') (ULift.up b')).app U
        ((y, z) : (Cube (Int (ULift.up.{v} a') (ULift.up c')) ⊗ Cube (Int (ULift.up.{v} c') (ULift.up b')) : SSet.{v}).obj U)) =
      (eComp SSet.{v} (xo h hv (φ.toOrderHom a')) (xo h hv (φ.toOrderHom c'))
        (xo h hv (φ.toOrderHom b'))).app U ((cf h hv φ hφ ⟨ULift.up a'⟩ ⟨ULift.up c'⟩ h₁).app U y,
        (cf h hv φ hφ ⟨ULift.up c'⟩ ⟨ULift.up b'⟩ h₂).app U z) :=
  by
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (cf_comp h hv φ hφ ⟨ULift.up a'⟩ ⟨ULift.up c'⟩ ⟨ULift.up b'⟩ h₁ h₂) U)
    ((y, z) : (Cube (Int (ULift.up.{v} a') (ULift.up c')) ⊗ Cube (Int (ULift.up.{v} c') (ULift.up b')) : SSet.{v}).obj U)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, tensorHom_app_apply] at e
  exact e

/-! ### Reading a proper interval map in a face -/

/-- **A proper interval map, on a cube point vanishing at an included face `w` (if `w` is interior),
is the cube map of the face `δ_w` at the read-off point.** -/
lemma fP_read (w : Fin (n + 3)) (hw : w ≠ k) (a' b' : Fin (n + 2)) (hab' : a' ≤ b')
    (hp : Proper (w.succAbove a') (w.succAbove b')) {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int (ULift.up.{v} (w.succAbove a')) (ULift.up (w.succAbove b')))).obj U)
    (hx : ∀ hh : w.succAbove a' < w ∧ w < w.succAbove b', cv x ⟨ULift.up w, hh.1, hh.2⟩ = cst 0 U) :
    (fP h hk0 hkm (w.succAbove a') (w.succAbove b') ((Fin.strictMono_succAbove w).monotone hab') hp).app U x =
      (cf h (adm_const hk0 hkm) (SimplexCategory.δ w) (adm_δ w hw) ⟨ULift.up a'⟩ ⟨ULift.up b'⟩ hab').app U
        ((rd (SimplexCategory.δ w) (strictMono_δ w) _ _ a' b' rfl rfl).app U x) := by
  by_cases hin : w.succAbove a' < w ∧ w < w.succAbove b'
  · -- `w` is interior: `x` is a direct image along `δ_w`
    have hxd := dir_rd_of_vanish (SimplexCategory.δ w) (strictMono_δ w) a' b' hab' x (fun s hs => by
      have : s.1.down = w := by
        by_contra hne
        obtain ⟨s'', hs''⟩ := Fin.exists_succAbove_eq hne
        exact hs s'' hs''
      have e : s = ⟨ULift.up w, hin.1, hin.2⟩ := Subtype.ext (ULift.ext this)
      rw [e]; exact hx hin)
    have hmab := (Fin.strictMono_succAbove w).monotone hab'
    have hfd := face_dir h (adm_const hk0 hkm) w (j₀ (w.succAbove a')) hw (j₀_ne_k hk0 hkm _) a' b' hab'
      (j₀_not_inside _ _) _ _ (pre_spec _ _ (ne_j₀_left _)) (pre_spec _ _ (ne_j₀_right hmab hp))
      (pre_le _ _ _ _ _ hmab)
    conv_lhs => rw [← hxd]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hfd U) _
  · rw [fP_eq h hk0 hkm _ _ _ hp w hw hin a' b' rfl rfl hab']
    rfl

/-! ### The positive pieces -/

/-- **The prescribed value on the positive face `t_c = 1`**: the composite of the proper interval
maps. -/
noncomputable def Mp (a c b : Fin (n + 3)) (h₁ : a < c) (h₂ : c < b) (hp₁ : Proper a c) (hp₂ : Proper c b) :
    Cube (Int (ULift.up.{v} a) (ULift.up b)) ⟶
      EnrichedCategory.Hom (V := SSet.{v}) (xo h (adm_const hk0 hkm) a) (xo h (adm_const hk0 hkm) b) :=
  lift (rdL _ _ _ (show ULift.up.{v} c < ULift.up b from h₂)) (rdR _ _ _ (show ULift.up.{v} a < ULift.up c from h₁)) ≫
    (fP h hk0 hkm a c h₁.le hp₁ ⊗ₘ fP h hk0 hkm c b h₂.le hp₂) ≫
      eComp SSet.{v} (xo h (adm_const hk0 hkm) a) (xo h (adm_const hk0 hkm) c) (xo h (adm_const hk0 hkm) b)

lemma Mp_app (a c b : Fin (n + 3)) (h₁ : a < c) (h₂ : c < b) (hp₁ : Proper a c) (hp₂ : Proper c b)
    {U : SimplexCategoryᵒᵖ} (x : (Cube (Int (ULift.up.{v} a) (ULift.up b))).obj U) :
    (Mp h hk0 hkm a c b h₁ h₂ hp₁ hp₂).app U x =
      (eComp SSet.{v} (xo h (adm_const hk0 hkm) a) (xo h (adm_const hk0 hkm) c) (xo h (adm_const hk0 hkm) b)).app U
        ((fP h hk0 hkm a c h₁.le hp₁).app U ((rdL _ _ _ (show ULift.up.{v} c < ULift.up b from h₂)).app U x),
          (fP h hk0 hkm c b h₂.le hp₂).app U ((rdR _ _ _ (show ULift.up.{v} a < ULift.up c from h₁)).app U x)) := rfl

/-- **Two positive pieces agree.** -/
lemma Mp_agree (a c c' b : Fin (n + 3)) (h₁ : a < c) (h₁₂ : c < c') (h₂ : c' < b) (hp₁ : Proper a c)
    (hp₂ : Proper c b) (hp₁' : Proper a c') (hp₂' : Proper c' b) {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int (ULift.up.{v} a) (ULift.up b))).obj U) (hx : cv x ⟨ULift.up c, h₁, lt_trans h₁₂ h₂⟩ = cst 1 U)
    (hx' : cv x ⟨ULift.up c', lt_trans h₁ h₁₂, h₂⟩ = cst 1 U) :
    (Mp h hk0 hkm a c b h₁ (lt_trans h₁₂ h₂) hp₁ hp₂).app U x =
      (Mp h hk0 hkm a c' b (lt_trans h₁ h₁₂) h₂ hp₁' hp₂').app U x := by
  rw [Mp_app, Mp_app]
  have hpcc' : Proper c c' := proper_left h₂.le hp₂
  have e1 := fP_glue_app h hk0 hkm c c' b h₁₂.le h₂.le hp₂
    ((rdL _ _ _ (show ULift.up.{v} c' < ULift.up b from h₂)).app U
      ((rdR _ _ _ (show ULift.up.{v} a < ULift.up c from h₁)).app U x))
    ((rdR _ _ _ (show ULift.up.{v} c < ULift.up c' from h₁₂)).app U
      ((rdR _ _ _ (show ULift.up.{v} a < ULift.up c from h₁)).app U x))
  rw [glue_split _ _ _ (show ULift.up.{v} c < ULift.up c' from h₁₂) (show ULift.up.{v} c' < ULift.up b from h₂) _ hx'] at e1
  have e2 := fP_glue_app h hk0 hkm a c c' h₁.le h₁₂.le hp₁'
    ((rdL _ _ _ (show ULift.up.{v} c < ULift.up c' from h₁₂)).app U
      ((rdL _ _ _ (show ULift.up.{v} c' < ULift.up b from h₂)).app U x))
    ((rdR _ _ _ (show ULift.up.{v} a < ULift.up c from h₁)).app U
      ((rdL _ _ _ (show ULift.up.{v} c' < ULift.up b from h₂)).app U x))
  rw [glue_split _ _ _ (show ULift.up.{v} a < ULift.up c from h₁) (show ULift.up.{v} c < ULift.up c' from h₁₂) _ hx] at e2
  rw [e1, e2, comp_assoc_app]
  rfl

/-! ### A positive and a negative piece -/

/-- **A positive and a negative piece agree.** -/
lemma Mp_canG_agree (w : Fin (n + 3)) (hw : w ≠ k) (a' c' b' : Fin (n + 2)) (h₁ : a' < c') (h₂ : c' < b')
    (hp₁ : Proper (w.succAbove a') (w.succAbove c')) (hp₂ : Proper (w.succAbove c') (w.succAbove b'))
    {U : SimplexCategoryᵒᵖ} (x : (Cube (Int (ULift.up.{v} (w.succAbove a')) (ULift.up (w.succAbove b')))).obj U)
    (hxc : cv x ⟨ULift.up (w.succAbove c'), Fin.strictMono_succAbove w h₁, Fin.strictMono_succAbove w h₂⟩ = cst 1 U)
    (hxw : ∀ hh : w.succAbove a' < w ∧ w < w.succAbove b', cv x ⟨ULift.up w, hh.1, hh.2⟩ = cst 0 U) :
    (Mp h hk0 hkm (w.succAbove a') (w.succAbove c') (w.succAbove b') (Fin.strictMono_succAbove w h₁)
      (Fin.strictMono_succAbove w h₂) hp₁ hp₂).app U x =
      (canG h (adm_const hk0 hkm) (SimplexCategory.δ w) (adm_δ w hw) (strictMono_δ w) (w.succAbove a') (w.succAbove b') a' b'
        rfl rfl (h₁.le.trans h₂.le)).app U x := by
  rw [Mp_app]
  have hL := fP_read h hk0 hkm w hw a' c' h₁.le hp₁
    ((rdL _ _ _ (show ULift.up.{v} (w.succAbove c') < ULift.up (w.succAbove b') from Fin.strictMono_succAbove w h₂)).app U x)
    (fun hh => hxw ⟨hh.1, lt_trans hh.2 (Fin.strictMono_succAbove w h₂)⟩)
  have hR := fP_read h hk0 hkm w hw c' b' h₂.le hp₂
    ((rdR _ _ _ (show ULift.up.{v} (w.succAbove a') < ULift.up (w.succAbove c') from Fin.strictMono_succAbove w h₁)).app U x)
    (fun hh => hxw ⟨lt_trans (Fin.strictMono_succAbove w h₁) hh.1, hh.2⟩)
  rw [hL, hR]
  have hy : cv ((rd (SimplexCategory.δ w) (strictMono_δ w) _ _ a' b' rfl rfl).app U x)
      ⟨ULift.up c', h₁, h₂⟩ = cst 1 U := hxc
  have e := cf_glue_app h (adm_const hk0 hkm) (SimplexCategory.δ w) (adm_δ w hw) a' c' b' h₁.le h₂.le
    ((rdL _ _ _ (show ULift.up.{v} c' < ULift.up b' from h₂)).app U
      ((rd (SimplexCategory.δ w) (strictMono_δ w) _ _ a' b' rfl rfl).app U x))
    ((rdR _ _ _ (show ULift.up.{v} a' < ULift.up c' from h₁)).app U
      ((rd (SimplexCategory.δ w) (strictMono_δ w) _ _ a' b' rfl rfl).app U x))
  rw [glue_split _ _ _ (show ULift.up.{v} a' < ULift.up c' from h₁) (show ULift.up.{v} c' < ULift.up b' from h₂) _ hy] at e
  change _ = (cf h (adm_const hk0 hkm) (SimplexCategory.δ w) (adm_δ w hw) ⟨ULift.up a'⟩ ⟨ULift.up b'⟩ (h₁.le.trans h₂.le)).app U
    ((rd (SimplexCategory.δ w) (strictMono_δ w) _ _ a' b' rfl rfl).app U x)
  rw [e]
  rfl

/-! ### Two negative pieces -/

/-- Two included faces agree on their common codimension-two face. -/
lemma canG_two_faces (θ₁ θ₂ : ⦋n⦌ ⟶ ⦋n + 1⦌) (hθ₁ : StrictMono θ₁.toOrderHom) (hθ₂ : StrictMono θ₂.toOrderHom)
    (φ₁ φ₂ : ⦋n + 1⦌ ⟶ ⦋n + 2⦌) (hφ₁ : Adm k φ₁) (hφ₂ : Adm k φ₂) (hm₁ : StrictMono φ₁.toOrderHom)
    (hm₂ : StrictMono φ₂.toOrderHom) (hχ : θ₁ ≫ φ₂ = θ₂ ≫ φ₁) (c d : Fin (n + 1)) (hcd : c ≤ d)
    (ha : φ₂.toOrderHom (θ₁.toOrderHom c) = (θ₂ ≫ φ₁).toOrderHom c)
    (hb : φ₂.toOrderHom (θ₁.toOrderHom d) = (θ₂ ≫ φ₁).toOrderHom d) :
    dir (θ₂ ≫ φ₁).toOrderHom.uliftMap ⟨ULift.up.{v} c⟩ ⟨ULift.up d⟩ hcd ≫
      canG h hv φ₁ hφ₁ hm₁ ((θ₂ ≫ φ₁).toOrderHom c) ((θ₂ ≫ φ₁).toOrderHom d) (θ₂.toOrderHom c)
        (θ₂.toOrderHom d) rfl rfl (hθ₂.monotone hcd) =
      dir (θ₂ ≫ φ₁).toOrderHom.uliftMap ⟨ULift.up.{v} c⟩ ⟨ULift.up d⟩ hcd ≫
        canG h hv φ₂ hφ₂ hm₂ ((θ₂ ≫ φ₁).toOrderHom c) ((θ₂ ≫ φ₁).toOrderHom d) (θ₁.toOrderHom c)
          (θ₁.toOrderHom d) ha hb (hθ₁.monotone hcd) := by
  have e₁ := dir_rxG θ₂ φ₁ hm₁ (θ₂ ≫ φ₁) rfl c d hcd rfl rfl
  have e₂ := dir_rxG θ₁ φ₂ hm₂ (θ₂ ≫ φ₁) hχ c d hcd ha hb
  have r₁ := (cf_restrict h hv θ₂ φ₁ hφ₁ ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd).symm
  have r₂ := (cf_restrict h hv θ₁ φ₂ hφ₂ ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd).symm
  have r₃ := cf_congr h hv hχ (adm_comp θ₁ hφ₂) (adm_comp θ₂ hφ₁) ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd
  unfold canG
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) e₁).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) r₁).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) e₂.symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) r₂.symm)
  rw [← r₃]
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (fun F => cf h hv (θ₁ ≫ φ₂) (adm_comp θ₁ hφ₂) ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd ≫ F)
    (eqToHom_trans _ _)

lemma NN_aux (j₁ j₂ : Fin (n + 3)) (hj₁ : j₁ ≠ k) (hj₂ : j₂ ≠ k) (θ₁ θ₂ : ⦋n⦌ ⟶ ⦋n + 1⦌)
    (hθ₁ : StrictMono θ₁.toOrderHom) (hθ₂ : StrictMono θ₂.toOrderHom)
    (hχ : θ₁ ≫ SimplexCategory.δ j₂ = θ₂ ≫ SimplexCategory.δ j₁) (m₂ : Fin (n + 2))
    (hrange : ∀ s : Fin (n + 2), s ≠ m₂ → ∃ s'', θ₂.toOrderHom s'' = s) (hm₂j : j₁.succAbove m₂ = j₂)
    (c d : Fin (n + 1)) (hcd : c ≤ d) {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int (ULift.up.{v} ((θ₂ ≫ SimplexCategory.δ j₁).toOrderHom c))
      (ULift.up ((θ₂ ≫ SimplexCategory.δ j₁).toOrderHom d)))).obj U)
    (hx : ∀ s : Int (ULift.up.{v} ((θ₂ ≫ SimplexCategory.δ j₁).toOrderHom c))
      (ULift.up ((θ₂ ≫ SimplexCategory.δ j₁).toOrderHom d)), (s.1.down = j₁ ∨ s.1.down = j₂) → cv x s = cst 0 U)
    (ha : (SimplexCategory.δ j₂).toOrderHom (θ₁.toOrderHom c) = (θ₂ ≫ SimplexCategory.δ j₁).toOrderHom c)
    (hb : (SimplexCategory.δ j₂).toOrderHom (θ₁.toOrderHom d) = (θ₂ ≫ SimplexCategory.δ j₁).toOrderHom d) :
    (canG h hv (SimplexCategory.δ j₁) (adm_δ j₁ hj₁) (strictMono_δ j₁) _ _ (θ₂.toOrderHom c)
      (θ₂.toOrderHom d) rfl rfl (hθ₂.monotone hcd)).app U x =
      (canG h hv (SimplexCategory.δ j₂) (adm_δ j₂ hj₂) (strictMono_δ j₂) _ _ (θ₁.toOrderHom c)
        (θ₁.toOrderHom d) ha hb (hθ₁.monotone hcd)).app U x := by
  have hχm : StrictMono (θ₂ ≫ SimplexCategory.δ j₁).toOrderHom := fun _ _ hxy => strictMono_δ j₁ (hθ₂ hxy)
  have hxd := dir_rd_of_vanish (θ₂ ≫ SimplexCategory.δ j₁) hχm c d hcd x (fun s hs => hx s (by
    by_cases h1 : s.1.down = j₁
    · exact Or.inl h1
    · right
      obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq h1
      by_cases h2 : t = m₂
      · rw [← ht, h2, hm₂j]
      · obtain ⟨s'', hs''⟩ := hrange t h2
        exact absurd (show (θ₂ ≫ SimplexCategory.δ j₁).toOrderHom s'' = s.1.down by
          change j₁.succAbove (θ₂.toOrderHom s'') = _; rw [hs'', ht]) (hs s'')))
  rw [← hxd]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (canG_two_faces h hv θ₁ θ₂ hθ₁ hθ₂ _ _ (adm_δ j₁ hj₁)
    (adm_δ j₂ hj₂) (strictMono_δ j₁) (strictMono_δ j₂) hχ c d hcd ha hb) U) _

end Horn

end CoherentHorn

end StableAdams.SectionedFibrationClassification
