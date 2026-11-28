module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.OuterFirst
public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.FaceThroughInterval
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.FaceRestriction

@[expose] public section

/-!
# Outer horns in the coherent nerve: fillers of the horn missing `0`

Every pair `L₁ : Q^{(1, m)} → C(x_1, x_m)` extending `g₁` and `L₀ : Q^{(0, m)} → C(x_0, x_m)` extending
`g₀`, with `L₀` on the top face `t_1 = 1` equal to the precomposition of `L₁` with `f_{01}`, is the pair
of maps of a filler of `Λ^0[m]`. Together with the restrictions of every filler this is the cubical
description of the horn missing `0`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentHorn

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

section Zero

variable {n : ℕ} (h : (horn.{max u v} (n + 2) (0 : Fin (n + 3)) : SSet.{max u v}) ⟶ hcNerve.{v, u} O)
  (L₁ : Cube (I1.{v} n) ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h (hv0 n) 1) (xo h (hv0 n) (Fin.last (n + 2))))
  (L₀ : Qc.{v} n ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h (hv0 n) 0) (xo h (hv0 n) (Fin.last (n + 2))))
  (hL₁ : (bd (I1.{v} n)).ι ≫ L₁ = g1 h) (hL₀ : (topBox.{v} n).ι ≫ L₀ = g0 h)
  (htop : glue (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up 1) (ULift.up (Fin.last (n + 2))) ≫ L₀ =
    (fPc h (hv0 n) 0 1 zero_lt_one'.le cont0_zero_one ⊗ₘ L₁) ≫ eComp SSet.{v} _ _ _)

include hL₁ in
lemma hL₁_app (U : SimplexCategoryᵒᵖ) (x : (Cube (I1.{v} n)).obj U)
    (hx : x ∈ (subG.{v} (0 : Fin (n + 3)) 1 (Fin.last (n + 2))).obj U) :
    L₁.app U x = (gG h (hv0 n) 1 (Fin.last (n + 2))).app U ⟨x, hx⟩ :=
  ConcreteCategory.congr_hom (NatTrans.congr_app hL₁ U) ⟨x, by rw [← subG_one]; exact hx⟩

include hL₀ in
lemma hL₀_app (U : SimplexCategoryᵒᵖ) (x : (Qc.{v} n).obj U)
    (hx : x ∈ (subG.{v} (0 : Fin (n + 3)) 0 (Fin.last (n + 2))).obj U) :
    L₀.app U x = (gG h (hv0 n) 0 (Fin.last (n + 2))).app U ⟨x, hx⟩ :=
  ConcreteCategory.congr_hom (NatTrans.congr_app hL₀ U) ⟨x, by rw [← subG_zero]; exact hx⟩

open scoped Classical in
/-- **The filler data**: the canonical interval maps, `L₁` and `L₀`. -/
noncomputable def fillData0 : CubeData (ULift.{v} (Fin (n + 3))) O where
  x t := xo h (hv0 n) t.as.down
  f a b hab := if hc : Cont (0 : Fin (n + 3)) a.as.down b.as.down then fPc h (hv0 n) a.as.down b.as.down hab hc
    else if ha : a.as.down = 1 then
      castI a b 1 (Fin.last (n + 2)) ha (not_cont0 hab hc).2 ≫ L₁ ≫ eqToHom (by rw [ha, (not_cont0 hab hc).2])
    else castI a b 0 (Fin.last (n + 2)) ((not_cont0 hab hc).1.resolve_right ha) (not_cont0 hab hc).2 ≫ L₀ ≫
      eqToHom (by rw [(not_cont0 hab hc).1.resolve_right ha, (not_cont0 hab hc).2])
  f_id a := by
    rw [dite_eq_left (cont0_self _)]
    exact fPc_id h (hv0 n) _ _
  comp a c b h₁ h₂ := by
    by_cases hc : Cont (0 : Fin (n + 3)) a.as.down b.as.down
    · rw [dite_eq_left hc, dite_eq_left (cont_left h₁.le h₂.le hc), dite_eq_left (cont_right h₁.le h₂.le hc)]
      exact fPc_comp h (hv0 n) _ _ _ h₁.le h₂.le hc
    · obtain ⟨ha01, hbl⟩ := not_cont0 (h₁.le.trans h₂.le) hc
      have hcl : c.as.down < Fin.last (n + 2) := hbl ▸ h₂
      have hac : Cont (0 : Fin (n + 3)) a.as.down c.as.down := cont0_of_lt_last hcl h₁.le
      rw [dite_eq_right hc, dite_eq_left hac]
      rcases ha01 with ha0 | ha1
      · have ha1 : ¬ a.as.down = 1 := by rw [ha0]; exact zero_ne_one'
        rw [dite_eq_right ha1]
        by_cases hc1 : c.as.down = 1
        · have hcb : ¬ Cont (0 : Fin (n + 3)) c.as.down b.as.down := by rw [hc1, hbl]; exact not_cont0_one_last
          rw [dite_eq_right hcb, dite_eq_left hc1]
          obtain ⟨⟨a⟩⟩ := a
          obtain ⟨⟨b⟩⟩ := b
          obtain ⟨⟨c⟩⟩ := c
          change a = 0 at ha0
          change b = Fin.last (n + 2) at hbl
          change c = 1 at hc1
          subst ha0 hbl hc1
          refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun yz => ?_)
          exact ConcreteCategory.congr_hom (NatTrans.congr_app htop U) yz
        · have hc1' : (1 : Fin (n + 3)) < c.as.down := by
            have h0 : (0 : Fin (n + 3)) < c.as.down := ha0 ▸ h₁
            have v1 := val_one' (n := n)
            simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.val_zero] at h0 hc1 v1 ⊢
            omega
          have hcb : Cont (0 : Fin (n + 3)) c.as.down b.as.down := cont0_of_one_lt hc1' (h₂.le)
          rw [dite_eq_left hcb]
          obtain ⟨⟨a⟩⟩ := a
          obtain ⟨⟨b⟩⟩ := b
          obtain ⟨⟨c⟩⟩ := c
          change a = 0 at ha0
          change b = Fin.last (n + 2) at hbl
          subst ha0 hbl
          refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun yz => ?_)
          obtain ⟨y, z⟩ := yz
          have hq := glue_mem_face (h₁ : ULift.up.{v} (0 : Fin (n + 3)) < ULift.up c)
            (h₂ : ULift.up c < ULift.up (Fin.last (n + 2)))
            ((y, z) : (Cube (Int (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up c)) ⊗
              Cube (Int (ULift.up.{v} c) (ULift.up (Fin.last (n + 2)))) : SSet.{v}).obj U)
          have e := L_appG h (hv0 n) 0 (Fin.last (n + 2)) L₀ (hL₀_app h L₀ hL₀)
            (.inl ⟨⟨ULift.up c, h₁, h₂⟩, hac, hcb⟩) _ hq
          change L₀.app U _ = (eComp SSet.{v} _ _ _).app U ((fPc h (hv0 n) 0 c h₁.le hac).app U y,
            (fPc h (hv0 n) c (Fin.last (n + 2)) h₂.le hcb).app U z)
          refine e.trans ((Mpc_app h (hv0 n) 0 c (Fin.last (n + 2)) h₁ h₂ _ _ _).trans ?_)
          rw [rdL_glue _ _ _ h₂, rdR_glue _ _ _ h₁]
      · have hcb : Cont (0 : Fin (n + 3)) c.as.down b.as.down := cont0_of_one_lt (ha1 ▸ h₁) h₂.le
        rw [dite_eq_left ha1, dite_eq_left hcb]
        obtain ⟨⟨a⟩⟩ := a
        obtain ⟨⟨b⟩⟩ := b
        obtain ⟨⟨c⟩⟩ := c
        change a = 1 at ha1
        change b = Fin.last (n + 2) at hbl
        subst ha1 hbl
        refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun yz => ?_)
        obtain ⟨y, z⟩ := yz
        have hq := glue_mem_face (h₁ : ULift.up.{v} (1 : Fin (n + 3)) < ULift.up c)
          (h₂ : ULift.up c < ULift.up (Fin.last (n + 2)))
          ((y, z) : (Cube (Int (ULift.up.{v} (1 : Fin (n + 3))) (ULift.up c)) ⊗
            Cube (Int (ULift.up.{v} c) (ULift.up (Fin.last (n + 2)))) : SSet.{v}).obj U)
        have e := L_appG h (hv0 n) 1 (Fin.last (n + 2)) L₁ (hL₁_app h L₁ hL₁)
          (.inl ⟨⟨ULift.up c, h₁, h₂⟩, hac, hcb⟩) _ hq
        change L₁.app U _ = (eComp SSet.{v} _ _ _).app U ((fPc h (hv0 n) 1 c h₁.le hac).app U y,
          (fPc h (hv0 n) c (Fin.last (n + 2)) h₂.le hcb).app U z)
        refine e.trans ((Mpc_app h (hv0 n) 1 c (Fin.last (n + 2)) h₁ h₂ _ _ _).trans ?_)
        rw [rdL_glue _ _ _ h₂, rdR_glue _ _ _ h₁]

include hL₁ hL₀ in
/-- **The faces of the filler are the faces of the horn**, on cube maps. -/
lemma fill_face_cube0 (j : Fin (n + 3)) (hj : j ≠ 0) (a₁ b₁ : Fin (n + 2)) (hab : a₁ ≤ b₁) :
    dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab ≫
      (fillData0 h L₁ L₀ hL₁ hL₀ htop).f ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩
        ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩ (mono_le (SimplexCategory.δ j).toOrderHom.uliftMap hab) =
      cf h (hv0 n) (SimplexCategory.δ j) (adm_δ j hj) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab := by
  classical
  have hmab := (Fin.strictMono_succAbove j).monotone hab
  by_cases hc : Cont (0 : Fin (n + 3)) (j.succAbove a₁) (j.succAbove b₁)
  · have hc' : Cont (0 : Fin (n + 3)) ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)).down
        ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)).down := hc
    dsimp only [fillData0]
    rw [dite_eq_left hc']
    exact face_dir h (hv0 n) j (jc hc) hj (jc_ne_k hc) a₁ b₁ hab (jc_not_inside hc) _ _
      (pre_spec _ _ (ne_jc_left hc)) (pre_spec _ _ (ne_jc_right hc)) (pre_le _ _ _ _ _ hmab)
  · obtain ⟨ha01, hT⟩ := not_cont0 hmab hc
    have hc' : ¬ Cont (0 : Fin (n + 3)) ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)).down
        ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)).down := hc
    have hja := Fin.succAbove_ne j a₁
    have hjb := Fin.succAbove_ne j b₁
    have hjT : j < Fin.last (n + 2) := by
      rw [hT] at hjb
      exact lt_of_le_of_ne (Fin.le_last _) (Ne.symm hjb)
    dsimp only [fillData0]
    rw [dite_eq_right hc']
    by_cases ha1 : j.succAbove a₁ = 1
    · have ha1' : ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)).down = 1 := ha1
      rw [dite_eq_left ha1']
      have hin : (1 : Fin (n + 3)) < j ∧ j < Fin.last (n + 2) := by
        refine ⟨?_, hjT⟩
        rw [ha1] at hja
        have v1 := val_one' (n := n)
        simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.val_zero] at hj hja v1 ⊢
        omega
      have claim := special_face h (hv0 n) 1 (Fin.last (n + 2)) L₁ (hL₁_app h L₁ hL₁) j hj a₁ b₁ hab ha1 hT hin
      rw [← Category.assoc, ← Category.assoc, Category.assoc (dir _ _ _ _), claim, Category.assoc, eqToHom_trans]
      exact Category.comp_id _
    · have ha1' : ¬ ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)).down = 1 := ha1
      rw [dite_eq_right ha1']
      have ha0 := ha01.resolve_right ha1
      have hin : (0 : Fin (n + 3)) < j ∧ j < Fin.last (n + 2) :=
        ⟨lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hj), hjT⟩
      have claim := special_face h (hv0 n) 0 (Fin.last (n + 2)) L₀ (hL₀_app h L₀ hL₀) j hj a₁ b₁ hab ha0 hT hin
      rw [← Category.assoc, ← Category.assoc, Category.assoc (dir _ _ _ _), claim, Category.assoc, eqToHom_trans]
      exact Category.comp_id _

/-- **The filler** of the horn missing `0`. -/
noncomputable def filler0 : EnrichedFunctor SSet.{v} (T.{v} (n + 2)) O := ofData _ _ (fillData0 h L₁ L₀ hL₁ hL₀ htop)

theorem filler0_face (j : Fin (n + 3)) (hj : j ≠ 0) :
    (hcNerve O).map (SimplexCategory.δ j).op (filler0 h L₁ L₀ hL₁ hL₀ htop) = Fφ h (SimplexCategory.δ j) (adm_δ j hj) := by
  refine eq_of_tmap (fun t => xo h (hv0 n) ((SimplexCategory.δ j).toOrderHom t.as.down)) (fun t => rfl)
    (Fφ_obj h (hv0 n) _ _) fun a' b' => ?_
  by_cases hab : a'.as ≤ b'.as
  · rw [← cancel_epi (cubeIso hab).inv]
    obtain ⟨⟨a₁⟩⟩ := a'
    obtain ⟨⟨b₁⟩⟩ := b'
    have e1 := toData_comp (SimplexCategory.δ j).toOrderHom.uliftMap (filler0 h L₁ L₀ hL₁ hL₀ htop) ⟨ULift.up a₁⟩
      ⟨ULift.up b₁⟩ hab
    have e2 := toData_ofData_f (fillData0 h L₁ L₀ hL₁ hL₀ htop)
      ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩
      ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩ (mono_le _ hab)
    have e3 := fill_face_cube0 h L₁ L₀ hL₁ hL₀ htop j hj a₁ b₁ hab
    have L1 : (cubeIso hab).inv ≫ tmap
        ((SimplicialThickening.functor (SimplexCategory.δ j).toOrderHom.uliftMap).comp SSet.{v}
          (filler0 h L₁ L₀ hL₁ hL₀ htop))
        (fun t => xo h (hv0 n) ((SimplexCategory.δ j).toOrderHom t.as.down)) (fun t => rfl) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ =
        (toData _ O ((SimplicialThickening.functor (SimplexCategory.δ j).toOrderHom.uliftMap).comp SSet.{v}
          (filler0 h L₁ L₀ hL₁ hL₀ htop))).f ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab := by
      unfold tmap
      rw [← Category.assoc]
      exact Category.comp_id _
    exact L1.trans (e1.trans ((congrArg (fun x => dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up a₁⟩
      ⟨ULift.up b₁⟩ hab ≫ x) e2).trans e3))
  · exact hom_ext_of_empty (nerve_path_empty hab) _ _

/-- **The filler fills the horn missing `0`.** -/
theorem filler0_spec : (horn.{max u v} (n + 2) (0 : Fin (n + 3))).ι ≫
    SSet.yonedaEquiv.symm (show (hcNerve.{v, u} O) _⦋n + 2⦌ from filler0 h L₁ L₀ hL₁ hL₀ htop) = h := by
  apply horn.hom_ext
  intro j hj
  rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← Category.assoc, horn.ι_ι,
    show stdSimplex.δ j = stdSimplex.map (SimplexCategory.δ j) from rfl, ← SSet.yonedaEquiv_naturality,
    Equiv.apply_symm_apply, filler0_face h L₁ L₀ hL₁ hL₀ htop j hj, horn_ι_eq_hσ.{max u v} j hj]
  rfl

lemma fG_filler0_eq (a b : T.{v} (n + 2)) (hab : a.as ≤ b.as) :
    fG h (hv0 n) (SSet.yonedaEquiv.symm (show (hcNerve.{v, u} O) _⦋n + 2⦌ from filler0 h L₁ L₀ hL₁ hL₀ htop))
      (filler0_spec h L₁ L₀ hL₁ hL₀ htop) a b hab = (fillData0 h L₁ L₀ hL₁ hL₀ htop).f a b hab := by
  have e1 := tmap_eq_of_eq (G := Fs (SSet.yonedaEquiv.symm (show (hcNerve.{v, u} O) _⦋n + 2⦌ from
      filler0 h L₁ L₀ hL₁ hL₀ htop))) (G' := filler0 h L₁ L₀ hL₁ hL₀ htop) (Equiv.apply_symm_apply _ _)
    (fun t => xo h (hv0 n) t.as.down) (filler_obj' h (hv0 n) _ (filler0_spec h L₁ L₀ hL₁ hL₀ htop)) (fun t => rfl) a b
  unfold fG
  rw [e1]
  exact toData_ofData_f (fillData0 h L₁ L₀ hL₁ hL₀ htop) a b hab

/-- The `f_{1m}` of the filler is `L₁`. -/
theorem fG_filler0_one :
    fG h (hv0 n) (SSet.yonedaEquiv.symm (show (hcNerve.{v, u} O) _⦋n + 2⦌ from filler0 h L₁ L₀ hL₁ hL₀ htop))
      (filler0_spec h L₁ L₀ hL₁ hL₀ htop) ⟨ULift.up 1⟩ ⟨ULift.up (Fin.last (n + 2))⟩ one_lt_last'.le = L₁ := by
  classical
  rw [fG_filler0_eq]
  have hc : ¬ Cont (0 : Fin (n + 3)) (⟨ULift.up.{v} (1 : Fin (n + 3))⟩ : T.{v} (n + 2)).as.down
      (⟨ULift.up.{v} (Fin.last (n + 2))⟩ : T.{v} (n + 2)).as.down := not_cont0_one_last
  have ha : (⟨ULift.up.{v} (1 : Fin (n + 3))⟩ : T.{v} (n + 2)).as.down = 1 := rfl
  dsimp only [fillData0]
  rw [dite_eq_right hc, dite_eq_left ha]
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  rfl

/-- The `f_{0m}` of the filler is `L₀`. -/
theorem fG_filler0_zero :
    fG h (hv0 n) (SSet.yonedaEquiv.symm (show (hcNerve.{v, u} O) _⦋n + 2⦌ from filler0 h L₁ L₀ hL₁ hL₀ htop))
      (filler0_spec h L₁ L₀ hL₁ hL₀ htop) ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩ (Fin.zero_le _) = L₀ := by
  classical
  rw [fG_filler0_eq]
  have hc : ¬ Cont (0 : Fin (n + 3)) (⟨ULift.up.{v} (0 : Fin (n + 3))⟩ : T.{v} (n + 2)).as.down
      (⟨ULift.up.{v} (Fin.last (n + 2))⟩ : T.{v} (n + 2)).as.down := not_cont0_zero_last
  have ha : ¬ (⟨ULift.up.{v} (0 : Fin (n + 3))⟩ : T.{v} (n + 2)).as.down = 1 := zero_ne_one'
  dsimp only [fillData0]
  rw [dite_eq_right hc, dite_eq_right ha]
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  rfl

end Zero

section Description

variable {n : ℕ} (h : (horn.{max u v} (n + 2) (0 : Fin (n + 3)) : SSet.{max u v}) ⟶ hcNerve.{v, u} O)

/-- **The cubical description of the horn missing `0`** (`m = n + 2 ≥ 2`):
(i) the intervals not contained in an included face are exactly `[0, m]` and `[1, m]`;
(ii) every filler has the canonical maps `fPc` on all other intervals;
(iii) every filler's `f_{1m}` restricts on `∂Q^{(1, m)}` to the known boundary map `g₁`;
(iv) every filler's `f_{0m}` restricts on the open box `(Q × {0}) ∪ (∂Q × Δ[1])` to `g₀`;
(v) every filler's `f_{0m}` on the top face `t_1 = 1` is `f_{01}` composed with `f_{1m}`;
(vi) on the top boundary of the box, `g₀` is the precomposition of `g₁` by `f_{01}`;
(vii) conversely every pair of extensions of `g₁` and `g₀` related by (v) is the pair of maps of a
filler. -/
theorem outer_horn_zero_description :
    (∀ a b : Fin (n + 3), a ≤ b → (Cont (0 : Fin (n + 3)) a b ↔ ¬ ((a = 0 ∨ a = 1) ∧ b = Fin.last (n + 2)))) ∧
    (∀ (σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O) (hσ : (horn.{max u v} (n + 2) (0 : Fin (n + 3))).ι ≫ σ = h)
        (a b : Fin (n + 3)) (hab : a ≤ b) (hc : Cont (0 : Fin (n + 3)) a b),
        fG h (hv0 n) σ hσ ⟨ULift.up a⟩ ⟨ULift.up b⟩ hab = fPc h (hv0 n) a b hab hc) ∧
    (∀ (σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O) (hσ : (horn.{max u v} (n + 2) (0 : Fin (n + 3))).ι ≫ σ = h),
        (bd (I1.{v} n)).ι ≫ fG h (hv0 n) σ hσ ⟨ULift.up 1⟩ ⟨ULift.up (Fin.last (n + 2))⟩ one_lt_last'.le = g1 h) ∧
    (∀ (σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O) (hσ : (horn.{max u v} (n + 2) (0 : Fin (n + 3))).ι ≫ σ = h),
        (topBox.{v} n).ι ≫ fG h (hv0 n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩ (Fin.zero_le _) = g0 h) ∧
    (∀ (σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O) (hσ : (horn.{max u v} (n + 2) (0 : Fin (n + 3))).ι ≫ σ = h),
        glue (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up 1) (ULift.up (Fin.last (n + 2))) ≫
          fG h (hv0 n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩ (Fin.zero_le _) =
        (fPc h (hv0 n) 0 1 zero_lt_one'.le cont0_zero_one ⊗ₘ
          fG h (hv0 n) σ hσ ⟨ULift.up 1⟩ ⟨ULift.up (Fin.last (n + 2))⟩ one_lt_last'.le) ≫ eComp SSet.{v} _ _ _) ∧
    (∀ {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U) (hx : x ∈ (topBox.{v} n).obj U) (h1 : cv x (c1 n) = cst 1 U),
      (g0 h).app U ⟨x, hx⟩ =
        (eComp SSet.{v} (xo h (hv0 n) 0) (xo h (hv0 n) 1) (xo h (hv0 n) (Fin.last (n + 2)))).app U
          ((fPc h (hv0 n) 0 1 zero_lt_one'.le cont0_zero_one).app U
            ((rdL _ _ _ (show ULift.up.{v} (1 : Fin (n + 3)) < ULift.up (Fin.last (n + 2)) from one_lt_last')).app U x),
          (g1 h).app U ⟨_, rdR_mem_bd x hx h1⟩)) ∧
    ∀ (L₁ : Cube (I1.{v} n) ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h (hv0 n) 1) (xo h (hv0 n) (Fin.last (n + 2))))
      (L₀ : Qc.{v} n ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h (hv0 n) 0) (xo h (hv0 n) (Fin.last (n + 2)))),
      (bd (I1.{v} n)).ι ≫ L₁ = g1 h → (topBox.{v} n).ι ≫ L₀ = g0 h →
      glue (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up 1) (ULift.up (Fin.last (n + 2))) ≫ L₀ =
        (fPc h (hv0 n) 0 1 zero_lt_one'.le cont0_zero_one ⊗ₘ L₁) ≫ eComp SSet.{v} _ _ _ →
      ∃ (σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O) (hσ : (horn.{max u v} (n + 2) (0 : Fin (n + 3))).ι ≫ σ = h),
        fG h (hv0 n) σ hσ ⟨ULift.up 1⟩ ⟨ULift.up (Fin.last (n + 2))⟩ one_lt_last'.le = L₁ ∧
        fG h (hv0 n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩ (Fin.zero_le _) = L₀ :=
  ⟨fun _ _ hab => cont0_iff hab, fun σ hσ a b hab hc => fG_cont h (hv0 n) σ hσ a b hab hc,
    fun σ hσ => fG_bd1 h σ hσ, fun σ hσ => fG_box0 h σ hσ, fun σ hσ => fG_top0 h σ hσ,
    fun x hx h1 => top_compat0 h x hx h1,
    fun L₁ L₀ hL₁ hL₀ htop => ⟨_, filler0_spec h L₁ L₀ hL₁ hL₀ htop, fG_filler0_one h L₁ L₀ hL₁ hL₀ htop,
      fG_filler0_zero h L₁ L₀ hL₁ hL₀ htop⟩⟩

end Description

end CoherentHorn

end StableAdams.SectionedFibrationClassification
