module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.IntervalMap
public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerFiller
public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerCubicalDescription
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Horns in the coherent nerve: the prescribed boundary data on an interval

For any horn `Λ^k[m] → N_hc C` and any interval `[a, b]`, the positive faces `t_c = 1` whose two halves
lie in included faces and the negative faces `t_w = 0` with `w ≠ k` carry prescribed maps which glue
to a map on their union. Every filler's cube map on `[a, b]` restricts on that union to the glued map.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentHorn

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-- Every vertex of a horn of dimension `≥ 2` lies in an included face. -/
lemma adm_const_any {n : ℕ} (k a : Fin (n + 3)) : Adm k (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 3), j ∉ ({k, a} : Finset (Fin (n + 3))) := by
    by_contra hc
    push Not at hc
    have h1 := Finset.card_le_card (show (Finset.univ : Finset (Fin (n + 3))) ⊆ {k, a} from fun j _ => hc j)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_le_two (a := k) (b := a)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  exact ⟨j, hj.1, fun _ => fun e => hj.2 e.symm⟩

section Horn

variable {n : ℕ} {k : Fin (n + 3)} (h : (horn.{max u v} (n + 2) k : SSet.{max u v}) ⟶ hcNerve.{v, u} O)
  (hv : ∀ a : Fin (n + 3), Adm k (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a))

lemma int_ne_left {a b : Fin (n + 3)} (w : Int (ULift.up.{v} a) (ULift.up b)) : a ≠ w.1.down :=
  fun e => (ne_of_lt w.2.1) (ULift.ext e)

lemma int_ne_right {a b : Fin (n + 3)} (w : Int (ULift.up.{v} a) (ULift.up b)) : b ≠ w.1.down :=
  fun e => (ne_of_lt w.2.2) (ULift.ext e.symm)

lemma int_le {a b : Fin (n + 3)} (w : Int (ULift.up.{v} a) (ULift.up b)) : a ≤ b :=
  (lt_trans (show a < w.1.down from w.2.1) w.2.2).le

/-- The known pieces of the cube of `[a, b]`. -/
abbrev PieceG (k a b : Fin (n + 3)) :=
  {c : Int (ULift.up.{v} a) (ULift.up b) // Cont k a c.1.down ∧ Cont k c.1.down b} ⊕
    {w : Int (ULift.up.{v} a) (ULift.up b) // w.1.down ≠ k}

/-- The face of a piece. -/
def pieceSubG {k a b : Fin (n + 3)} : PieceG.{v} k a b → (Cube (Int (ULift.up.{v} a) (ULift.up b))).Subcomplex
  | .inl c => face c.1 1
  | .inr w => face w.1 0

/-- The union of the known pieces. -/
def subG (k a b : Fin (n + 3)) : (Cube (Int (ULift.up.{v} a) (ULift.up b))).Subcomplex :=
  ⨆ p : PieceG.{v} k a b, pieceSubG p

lemma mem_subG_iff {a b : Fin (n + 3)} {U : SimplexCategoryᵒᵖ} (x : (Cube (Int (ULift.up.{v} a) (ULift.up b))).obj U) :
    x ∈ (subG k a b).obj U ↔ ∃ p : PieceG.{v} k a b, x ∈ (pieceSubG p).obj U := by
  change x ∈ (⨆ p : PieceG.{v} k a b, pieceSubG p : (Cube _).Subcomplex).obj U ↔ _
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]

/-- **The prescribed map on a piece.** -/
noncomputable def pieceMapG {a b : Fin (n + 3)} : PieceG.{v} k a b → (Cube (Int (ULift.up.{v} a) (ULift.up b)) ⟶
    EnrichedCategory.Hom (V := SSet.{v}) (xo h hv a) (xo h hv b))
  | .inl c => Mpc h hv a c.1.1.down b c.1.2.1 c.1.2.2 c.2.1 c.2.2
  | .inr w => canG h hv (SimplexCategory.δ w.1.1.down) (adm_δ _ w.2) (strictMono_δ _) a b
      (pre _ a (int_ne_left w.1)) (pre _ b (int_ne_right w.1)) (pre_spec _ _ _) (pre_spec _ _ _)
      (pre_le _ _ _ _ _ (int_le w.1))

lemma pieceMapG_agree {a b : Fin (n + 3)} (p p' : PieceG.{v} k a b) {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int (ULift.up.{v} a) (ULift.up b))).obj U)
    (hp : x ∈ (pieceSubG p).obj U) (hp' : x ∈ (pieceSubG p').obj U) :
    (pieceMapG h hv p).app U x = (pieceMapG h hv p').app U x := by
  have key : ∀ (c : {c : Int (ULift.up.{v} a) (ULift.up b) // Cont k a c.1.down ∧ Cont k c.1.down b})
      (w : {w : Int (ULift.up.{v} a) (ULift.up b) // w.1.down ≠ k}), cv x c.1 = cst 1 U → cv x w.1 = cst 0 U →
      (pieceMapG h hv (.inl c)).app U x = (pieceMapG h hv (.inr w)).app U x := by
    intro c w hc hw
    have hcw : c.1.1.down ≠ w.1.1.down := fun e => by
      have : c.1 = w.1 := Subtype.ext (ULift.ext e)
      rw [this, hw] at hc
      have := congrArg (fun z => (stdSimplex.objEquiv z).toOrderHom 0) hc
      exact absurd (show (0 : Fin 2) = 1 from this) (by decide)
    have h0 := pre_spec w.1.1.down a (int_ne_left w.1)
    have hcc := pre_spec w.1.1.down c.1.1.down hcw
    have ht := pre_spec w.1.1.down b (int_ne_right w.1)
    exact Mpc_canG_agree' h hv a c.1.1.down b w.1.1.down w.2 _ _ _ h0 hcc ht
      ((Fin.strictMono_succAbove _).lt_iff_lt.1 (by rw [h0, hcc]; exact c.1.2.1))
      ((Fin.strictMono_succAbove _).lt_iff_lt.1 (by rw [hcc, ht]; exact c.1.2.2))
      c.1.2.1 c.1.2.2 c.2.1 c.2.2 _ x hc (fun hh => hw)
  rcases p with c | w <;> rcases p' with c' | w'
  · rcases lt_trichotomy c.1.1.down c'.1.1.down with hlt | heq | hlt
    · exact Mpc_agree h hv a c.1.1.down c'.1.1.down b c.1.2.1 hlt c'.1.2.2 _ _ _ _ x hp hp'
    · obtain rfl : c = c' := Subtype.ext (Subtype.ext (ULift.ext heq))
      rfl
    · exact (Mpc_agree h hv a c'.1.1.down c.1.1.down b c'.1.2.1 hlt c.1.2.2 _ _ _ _ x hp' hp).symm
  · exact key c w' hp hp'
  · exact (key c' w hp' hp).symm
  · exact canG_neg_agree h hv _ _ w.2 w'.2 a b _ _ _ _
      (pre_spec _ _ _) (pre_spec _ _ _) (pre_spec _ _ _) (pre_spec _ _ _) _ _ x (fun s hs => by
        rcases hs with hs | hs
        · have : s = w.1 := Subtype.ext (ULift.ext hs)
          rw [this]; exact hp
        · have : s = w'.1 := Subtype.ext (ULift.ext hs)
          rw [this]; exact hp')

/-- **The glued prescribed map** on the union of the known pieces of `[a, b]`. -/
noncomputable def gG (a b : Fin (n + 3)) : ((subG k a b : (Cube (Int (ULift.up.{v} a) (ULift.up b))).Subcomplex) : SSet.{v}) ⟶
    EnrichedCategory.Hom (V := SSet.{v}) (xo h hv a) (xo h hv b) where
  app U := ↾fun x => (pieceMapG h hv ((mem_subG_iff x.1).1 x.2).choose).app U x.1
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun x => by
    have hx := ((mem_subG_iff x.1).1 x.2).choose_spec
    have hx' := ((mem_subG_iff ((Cube _).map θ x.1)).1 ((subG k a b).map θ x.2)).choose_spec
    exact (pieceMapG_agree h hv _ _ _ hx' ((pieceSubG _).map θ hx)).trans
      (NatTrans.naturality_apply (pieceMapG h hv ((mem_subG_iff x.1).1 x.2).choose) θ x.1)

lemma gG_app {a b : Fin (n + 3)} (p : PieceG.{v} k a b) {U : SimplexCategoryᵒᵖ}
    (x : ((subG k a b : (Cube (Int (ULift.up.{v} a) (ULift.up b))).Subcomplex) : SSet.{v}).obj U)
    (hp : x.1 ∈ (pieceSubG p).obj U) : (gG h hv a b).app U x = (pieceMapG h hv p).app U x.1 :=
  pieceMapG_agree h hv _ _ _ ((mem_subG_iff x.1).1 x.2).choose_spec hp

/-! ### The cube maps of a filler -/

variable (σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O) (hσ : (horn.{max u v} (n + 2) k).ι ≫ σ = h)

include hσ in
lemma filler_obj' (t : T.{v} (n + 2)) : (Fs σ).obj t = xo h hv t.as.down :=
  congrArg (fun G : EnrichedFunctor SSet.{v} (T.{v} 0) O => G.obj (SimplicialThickening.mk (ULift.up 0)))
    (filler_restrict h σ hσ (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ t.as.down) (hv _))

/-- **The cube maps of a filler**, with the objects of the horn. -/
noncomputable def fG (a b : T.{v} (n + 2)) (hab : a.as ≤ b.as) :
    Cube (Int a.as b.as) ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h hv a.as.down) (xo h hv b.as.down) :=
  (cubeIso hab).inv ≫ tmap (Fs σ) (fun t => xo h hv t.as.down) (filler_obj' h hv σ hσ) a b

lemma fG_comp (a c b : T.{v} (n + 2)) (h₁ : a.as ≤ c.as) (h₂ : c.as ≤ b.as) :
    glue a.as c.as b.as ≫ fG h hv σ hσ a b (h₁.trans h₂) =
      (fG h hv σ hσ a c h₁ ⊗ₘ fG h hv σ hσ c b h₂) ≫ eComp SSet.{v} _ _ _ := by
  unfold fG
  rw [← Category.assoc, glue_cubeIso_inv a c b h₁ h₂, Category.assoc,
    show EnrichedCategory.comp (V := SSet.{v}) a c b = eComp SSet.{v} a c b from rfl, tmap_comp,
    ← Category.assoc, tensorHom_comp_tensorHom]

lemma fG_dir {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) (a' b' : T.{v} q) (hab : a'.as ≤ b'.as) :
    dir φ.toOrderHom.uliftMap a' b' hab ≫ fG h hv σ hσ ⟨φ.toOrderHom.uliftMap a'.as⟩ ⟨φ.toOrderHom.uliftMap b'.as⟩
      (mono_le _ hab) = cf h hv φ hφ a' b' hab := by
  have e1 := tmap_eq_of_eq (filler_restrict h σ hσ φ hφ) (fun t => xo h hv (φ.toOrderHom t.as.down))
    (fun t => filler_obj' h hv σ hσ _) (Fφ_obj h hv φ hφ) a' b'
  have e2 := tmap_functor_comp φ.toOrderHom.uliftMap (Fs σ)
    (fun t => xo h hv t.as.down) (filler_obj' h hv σ hσ) a' b'
  unfold cf fG dir
  change _ = (cubeIso hab).inv ≫ tmap (Fφ h φ hφ) _ (Fφ_obj h hv φ hφ) a' b'
  rw [← e1]
  refine Eq.trans ?_ (congrArg ((cubeIso hab).inv ≫ ·) e2).symm
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rfl

lemma fG_eq_canG (J : Fin (n + 3)) (hJ : J ≠ k) (a' b' : Fin (n + 2)) (hab' : a' ≤ b')
    (hnin : ¬ (J.succAbove a' < J ∧ J < J.succAbove b')) :
    fG h hv σ hσ ⟨(SimplexCategory.δ J).toOrderHom.uliftMap (ULift.up.{v} a')⟩
      ⟨(SimplexCategory.δ J).toOrderHom.uliftMap (ULift.up.{v} b')⟩ (mono_le _ hab') =
      canG h hv (SimplexCategory.δ J) (adm_δ J hJ) (strictMono_δ J) _ _ a' b' rfl rfl hab' := by
  have hfull : ∀ s : Fin (n + 3), J.succAbove a' < s → s < J.succAbove b' → ∃ s'', J.succAbove s'' = s :=
    fun s h1 h2 => Fin.exists_succAbove_eq (by rintro rfl; exact hnin ⟨h1, h2⟩)
  unfold canG
  rw [← fG_dir h hv σ hσ (SimplexCategory.δ J) (adm_δ J hJ) ⟨ULift.up a'⟩ ⟨ULift.up b'⟩ hab']
  have hR := rxG_dir_full (SimplexCategory.δ J) (strictMono_δ J) a' b' hab' hfull
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hR U) x
  exact (congrArg ((fG h hv σ hσ ⟨(SimplexCategory.δ J).toOrderHom.uliftMap (ULift.up.{v} a')⟩
    ⟨(SimplexCategory.δ J).toOrderHom.uliftMap (ULift.up.{v} b')⟩ (mono_le _ hab')).app U) hx).symm

lemma fG_eq_canG' (J : Fin (n + 3)) (hJ : J ≠ k) (a b : Fin (n + 3)) (hab : a ≤ b) (a' b' : Fin (n + 2))
    (ha : J.succAbove a' = a) (hb : J.succAbove b' = b) (hab' : a' ≤ b') (hnin : ¬ (a < J ∧ J < b)) :
    fG h hv σ hσ ⟨ULift.up a⟩ ⟨ULift.up b⟩ hab =
      canG h hv (SimplexCategory.δ J) (adm_δ J hJ) (strictMono_δ J) a b a' b' ha hb hab' := by
  subst ha hb
  exact fG_eq_canG h hv σ hσ J hJ a' b' hab' hnin

/-- **Every filler has the canonical interval maps on intervals in included faces.** -/
theorem fG_cont (a b : Fin (n + 3)) (hab : a ≤ b) (hc : Cont k a b) :
    fG h hv σ hσ ⟨ULift.up a⟩ ⟨ULift.up b⟩ hab = fPc h hv a b hab hc :=
  fG_eq_canG' h hv σ hσ (jc hc) (jc_ne_k hc) a b hab _ _ (pre_spec _ _ _) (pre_spec _ _ _)
    (pre_le _ _ _ _ _ hab) (jc_not_inside hc)

lemma fG_glue_app (a c b : Fin (n + 3)) (h₁ : a ≤ c) (h₂ : c ≤ b) {U : SimplexCategoryᵒᵖ}
    (y : (Cube (Int (ULift.up.{v} a) (ULift.up c))).obj U) (z : (Cube (Int (ULift.up.{v} c) (ULift.up b))).obj U) :
    (fG h hv σ hσ ⟨ULift.up a⟩ ⟨ULift.up b⟩ (h₁.trans h₂)).app U ((glue (ULift.up.{v} a) (ULift.up c) (ULift.up b)).app U
      ((y, z) : (Cube (Int (ULift.up.{v} a) (ULift.up c)) ⊗ Cube (Int (ULift.up.{v} c) (ULift.up b)) : SSet.{v}).obj U)) =
      (eComp SSet.{v} (xo h hv a) (xo h hv c) (xo h hv b)).app U
        ((fG h hv σ hσ ⟨ULift.up a⟩ ⟨ULift.up c⟩ h₁).app U y,
        (fG h hv σ hσ ⟨ULift.up c⟩ ⟨ULift.up b⟩ h₂).app U z) := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (fG_comp h hv σ hσ ⟨ULift.up a⟩ ⟨ULift.up c⟩
    ⟨ULift.up b⟩ h₁ h₂) U)
    ((y, z) : (Cube (Int (ULift.up.{v} a) (ULift.up c)) ⊗ Cube (Int (ULift.up.{v} c) (ULift.up b)) : SSet.{v}).obj U)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, tensorHom_app_apply] at e
  exact e

lemma fG_neg (w : Fin (n + 3)) (hw : w ≠ k) (a b : Fin (n + 3)) (hab : a ≤ b) (a' b' : Fin (n + 2))
    (ha : w.succAbove a' = a) (hb : w.succAbove b' = b) (hab' : a' ≤ b') {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int (ULift.up.{v} a) (ULift.up b))).obj U)
    (hx : ∀ s : Int (ULift.up.{v} a) (ULift.up b), s.1.down = w → cv x s = cst 0 U) :
    (fG h hv σ hσ ⟨ULift.up a⟩ ⟨ULift.up b⟩ hab).app U x =
      (canG h hv (SimplexCategory.δ w) (adm_δ w hw) (strictMono_δ w) a b a' b' ha hb hab').app U x := by
  subst ha hb
  have hxd := dir_rd_of_vanish (SimplexCategory.δ w) (strictMono_δ w) a' b' hab' x (fun s hs => hx s (by
    by_contra hne
    obtain ⟨s'', hs''⟩ := Fin.exists_succAbove_eq hne
    exact hs s'' hs''))
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (fG_dir h hv σ hσ (SimplexCategory.δ w) (adm_δ w hw)
    ⟨ULift.up a'⟩ ⟨ULift.up b'⟩ hab') U) ((rd (SimplexCategory.δ w) (strictMono_δ w) _ _ a' b' rfl rfl).app U x)
  refine Eq.trans ?_ (e.trans ?_)
  · exact congrArg ((fG h hv σ hσ ⟨ULift.up ((SimplexCategory.δ w).toOrderHom a')⟩
      ⟨ULift.up ((SimplexCategory.δ w).toOrderHom b')⟩ hab).app U) hxd.symm
  · rfl

/-- **Every filler's cube map on `[a, b]` restricts on the known pieces to the glued map.** -/
theorem fG_subG (a b : Fin (n + 3)) (hab : a ≤ b) :
    (subG k a b).ι ≫ fG h hv σ hσ ⟨ULift.up a⟩ ⟨ULift.up b⟩ hab = gG h hv a b := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨p, hp⟩ := (mem_subG_iff x.1).1 x.2
  change (fG h hv σ hσ _ _ _).app U x.1 = _
  rw [gG_app h hv p x hp]
  rcases p with c | w
  · have hc1 : a < c.1.1.down := c.1.2.1
    have hc2 : c.1.1.down < b := c.1.2.2
    have hsplit := glue_split _ _ _ (show ULift.up.{v} a < ULift.up c.1.1.down from hc1)
      (show ULift.up.{v} c.1.1.down < ULift.up b from hc2) x.1 hp
    rw [← hsplit, fG_glue_app h hv σ hσ a c.1.1.down b hc1.le hc2.le,
      fG_cont h hv σ hσ _ _ _ c.2.1, fG_cont h hv σ hσ _ _ _ c.2.2, hsplit]
    rfl
  · exact fG_neg h hv σ hσ w.1.1.down w.2 a b hab _ _
      (pre_spec _ _ _) (pre_spec _ _ _) _ x.1 (fun s hs => by
        have : s = w.1 := Subtype.ext (ULift.ext hs)
        rw [this]; exact hp)

end Horn

end CoherentHorn

end StableAdams.SectionedFibrationClassification
