module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.CubicalHornMap
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.FaceRestriction
import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.CubicalHorn

@[expose] public section

/-!
# Horns in the coherent nerve: fillers from cube extensions

Every extension `L : (Δ[1])^{(0, m)} → C(x_0, x_m)` of the prescribed map on the cubical horn `H_k`
gives, together with the proper interval maps, a coherent `m`-simplex filling the inner horn.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentHorn

universe v u w

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

section Horn

variable {n : ℕ} {k : Fin (n + 3)} (h : (horn.{max u v} (n + 2) k : SSet.{max u v}) ⟶ hcNerve.{v, u} O)
  (hk0 : 0 < k) (hkm : k < Fin.last (n + 2))
  (hv : ∀ a : Fin (n + 3), Adm k (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a))

/-- Cubes with endpoints `0` and `m`, identified with `(Δ[1])^{(0, m)}`. -/
def castQ (a b : T.{v} (n + 2)) (ha : a.as.down = 0) (hb : b.as.down = Fin.last (n + 2)) :
    Cube (Int a.as b.as) ⟶ Qc.{v} n where
  app U := ↾fun x => mkC fun w => cv x ⟨w.1,
    by have e : a.as = ULift.up 0 := ULift.ext ha; rw [e]; exact w.2.1,
    by have e : b.as = ULift.up (Fin.last (n + 2)) := ULift.ext hb; rw [e]; exact w.2.2⟩
  naturality _ _ _ := rfl

lemma not_proper {a b : Fin (n + 3)} (hp : ¬ Proper a b) : a = 0 ∧ b = Fin.last (n + 2) := Classical.not_not.1 hp

lemma rdL_glue (a c b : Fin (n + 3)) (h₂ : c < b) {U : SimplexCategoryᵒᵖ}
    (y : (Cube (Int (ULift.up.{v} a) (ULift.up c))).obj U) (z : (Cube (Int (ULift.up.{v} c) (ULift.up b))).obj U) :
    (rdL _ _ _ (show ULift.up.{v} c < ULift.up b from h₂)).app U ((glue _ _ _).app U
      ((y, z) : (Cube (Int (ULift.up.{v} a) (ULift.up c)) ⊗ Cube (Int (ULift.up.{v} c) (ULift.up b)) : SSet.{v}).obj U)) = y := by
  change cv _ = cv y
  funext w
  change (if hh : w.1 < ULift.up c then _ else _) = _
  rw [dite_eq_left w.2.2]

lemma rdR_glue (a c b : Fin (n + 3)) (h₁ : a < c) {U : SimplexCategoryᵒᵖ}
    (y : (Cube (Int (ULift.up.{v} a) (ULift.up c))).obj U) (z : (Cube (Int (ULift.up.{v} c) (ULift.up b))).obj U) :
    (rdR _ _ _ (show ULift.up.{v} a < ULift.up c from h₁)).app U ((glue _ _ _).app U
      ((y, z) : (Cube (Int (ULift.up.{v} a) (ULift.up c)) ⊗ Cube (Int (ULift.up.{v} c) (ULift.up b)) : SSet.{v}).obj U)) = z := by
  change cv _ = cv z
  funext w
  change (if hh : w.1 < ULift.up c then _ else if hh' : ULift.up c < w.1 then _ else _) = _
  rw [dite_eq_right (not_lt.2 w.2.1.le), dite_eq_left w.2.1]

variable (L : Qc.{v} n ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h (adm_const hk0 hkm) 0) (xo h (adm_const hk0 hkm) (Fin.last (n + 2))))
  (hL : (hornK (kc hk0 hkm)).ι ≫ L = gH h hk0 hkm)

include hL in
lemma L_app (p : Piece hk0 hkm) {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U)
    (hp : x ∈ (pieceSub hk0 hkm p).obj U) : L.app U x = (pieceMap h hk0 hkm p).app U x := by
  have hx : x ∈ (hornK (kc hk0 hkm)).obj U := (mem_hornK_iff_piece hk0 hkm x).2 ⟨p, hp⟩
  have := ConcreteCategory.congr_hom (NatTrans.congr_app hL U) ⟨x, hx⟩
  exact this.trans (gH_app h hk0 hkm p ⟨x, hx⟩ hp)

open scoped Classical in
/-- **The filler data**: the proper interval maps and `L`. -/
noncomputable def fillData : CubeData (ULift.{v} (Fin (n + 3))) O where
  x t := xo h (adm_const hk0 hkm) t.as.down
  f a b hab := if hp : Proper a.as.down b.as.down then fP h hk0 hkm a.as.down b.as.down hab hp
    else castQ a b (not_proper hp).1 (not_proper hp).2 ≫ L ≫ eqToHom (by rw [(not_proper hp).1, (not_proper hp).2])
  f_id a := by
    have hp : Proper a.as.down a.as.down := fun hh => by
      have := congrArg Fin.val (hh.1.symm.trans hh.2); simp at this
    rw [dite_eq_left hp]
    exact fP_id h hk0 hkm _ hp
  comp a c b h₁ h₂ := by
    by_cases hp : Proper a.as.down b.as.down
    · rw [dite_eq_left hp, dite_eq_left (proper_left h₂.le hp), dite_eq_left (proper_right h₁.le hp)]
      exact fP_comp h hk0 hkm _ _ _ h₁.le h₂.le hp
    · have hpc : Proper a.as.down c.as.down := fun hh => (ne_of_lt h₂) (ULift.ext (hh.2.trans (not_proper hp).2.symm))
      have hpc' : Proper c.as.down b.as.down := fun hh => (ne_of_lt h₁) (ULift.ext ((not_proper hp).1.trans hh.1.symm))
      rw [dite_eq_right hp, dite_eq_left hpc, dite_eq_left hpc']
      obtain ⟨⟨a⟩⟩ := a
      obtain ⟨⟨b⟩⟩ := b
      obtain ⟨⟨c⟩⟩ := c
      have ha0 : a = 0 := (not_proper hp).1
      have hbt : b = Fin.last (n + 2) := (not_proper hp).2
      subst ha0 hbt
      refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun yz => ?_)
      obtain ⟨y, z⟩ := yz
      have hq := glue_mem_face (h₁ : ULift.up.{v} (0 : Fin (n + 3)) < ULift.up c) (h₂ : ULift.up c < ULift.up (Fin.last (n + 2)))
        ((y, z) : (Cube (Int (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up c)) ⊗
          Cube (Int (ULift.up.{v} c) (ULift.up (Fin.last (n + 2)))) : SSet.{v}).obj U)
      have e := L_app h hk0 hkm L hL (.inl ⟨ULift.up c, h₁, h₂⟩) _ hq
      change L.app U _ = (eComp SSet.{v} _ _ _).app U ((fP h hk0 hkm 0 c h₁.le hpc).app U y,
        (fP h hk0 hkm c (Fin.last (n + 2)) h₂.le hpc').app U z)
      refine e.trans ((Mp_app h hk0 hkm 0 c (Fin.last (n + 2)) h₁ h₂ _ _ _).trans ?_)
      rw [rdL_glue _ _ _ h₂, rdR_glue _ _ _ h₁]

lemma toData_ofData_f {J : Type v} [LinearOrder J] (D : CubeData J O) (a b : SimplicialThickening J) (hab : a.as ≤ b.as) :
    (toData J O (ofData J O D)).f a b hab = D.f a b hab := by
  classical
  change (cubeIso hab).inv ≫ (if h' : a.as ≤ b.as then (cubeIso h').hom ≫ D.f a b h' else fromEmpty h' _) = _
  rw [dite_eq_left hab, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The read-off of the face `δ_j` recovers the point. -/
lemma rxG_castQ_dir (j : Fin (n + 3)) (a₁ b₁ : Fin (n + 2)) (hab : a₁ ≤ b₁) (h0 : j.succAbove a₁ = 0)
    (hT : j.succAbove b₁ = Fin.last (n + 2)) {U : SimplexCategoryᵒᵖ} (y : (Cube (Int (ULift.up.{v} a₁) (ULift.up b₁))).obj U) :
    (rxG (SimplexCategory.δ j) (strictMono_δ j) 0 (Fin.last (n + 2)) a₁ b₁ h0 hT).app U
      ((castQ ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩ ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩ h0 hT).app U
        ((dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab).app U y)) = y := by
  change cv _ = cv y
  funext s
  exact dir_val_of_injective (SimplexCategory.δ j).toOrderHom.uliftMap
    (fun x y e => ULift.ext ((strictMono_δ j).injective (congrArg ULift.down e))) _ _ hab y s _ rfl

lemma mono_le {J K : Type v} [LinearOrder J] [LinearOrder K] (f : J →o K) {a b : J} (hab : a ≤ b) : f a ≤ f b :=
  f.monotone hab

include hL in
/-- **The faces of the filler are the faces of the horn**, on cube maps. -/
lemma fill_face_cube (j : Fin (n + 3)) (hj : j ≠ k) (a₁ b₁ : Fin (n + 2)) (hab : a₁ ≤ b₁) :
    dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab ≫
      (fillData h hk0 hkm L hL).f ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩
        ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩ (mono_le (SimplexCategory.δ j).toOrderHom.uliftMap hab) =
      cf h (adm_const hk0 hkm) (SimplexCategory.δ j) (adm_δ j hj) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab := by
  classical
  by_cases hp : Proper (j.succAbove a₁) (j.succAbove b₁)
  · have hp' : Proper ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)).down
        ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)).down := hp
    dsimp only [fillData]
    rw [dite_eq_left hp']
    have hmab := (Fin.strictMono_succAbove j).monotone hab
    exact face_dir h (adm_const hk0 hkm) j (j₀ (j.succAbove a₁)) hj (j₀_ne_k hk0 hkm _) a₁ b₁ hab (j₀_not_inside _ _) _ _
      (pre_spec _ _ (ne_j₀_left _)) (pre_spec _ _ (ne_j₀_right hmab hp)) (pre_le _ _ _ _ _ hmab)
  · obtain ⟨h0, hT⟩ := not_proper hp
    have hp' : ¬ Proper ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)).down
        ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)).down := hp
    dsimp only [fillData]
    rw [dite_eq_right hp']
    have hj0 : 0 < j := by
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exfalso; rw [Fin.succAbove_zero] at h0; exact Fin.succ_ne_zero _ h0
      · exact Fin.succ_pos _
    have hjT : j < Fin.last (n + 2) := by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · exact Fin.castSucc_lt_last _
      · exfalso; rw [Fin.succAbove_last] at hT; exact Fin.castSucc_ne_last _ hT
    let jc : Co.{v} n := ⟨ULift.up j, hj0, hjT⟩
    have hjc : jc ≠ kc hk0 hkm := fun e => hj (congrArg (fun w : Co.{v} n => w.1.down) e)
    have claim : dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab ≫
        castQ ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩ ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩ h0 hT ≫ L =
        cf h (adm_const hk0 hkm) (SimplexCategory.δ j) (adm_δ j hj) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab ≫
          eqToHom (congrArg₂ (fun x y => EnrichedCategory.Hom (V := SSet.{v}) (xo h (adm_const hk0 hkm) x) (xo h (adm_const hk0 hkm) y)) h0 hT) := by
      refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => ?_)
      have hmem : (castQ ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩ ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩
          h0 hT).app U ((dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab).app U y) ∈
          (pieceSub hk0 hkm (.inr ⟨jc, hjc⟩)).obj U :=
        dir_val_notMem (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab y
          ⟨ULift.up j, by change j.succAbove a₁ < j; rw [h0]; exact hj0,
            by change j < j.succAbove b₁; rw [hT]; exact hjT⟩
          (fun (t : ULift.{v} (Fin (n + 2))) e => Fin.succAbove_ne j t.down (congrArg ULift.down e))
      refine (L_app h hk0 hkm L hL _ _ hmem).trans ?_
      have e := canG_preimage h (adm_const hk0 hkm) (SimplexCategory.δ j) (adm_δ j (down_ne_k hk0 hkm hjc)) (strictMono_δ j) 0
        (Fin.last (n + 2)) _ _ a₁ b₁ (pre_spec _ _ (zero_ne_co jc)) (pre_spec _ _ (top_ne_co jc)) h0 hT
        (pre_le _ _ _ _ _ (Fin.zero_le _)) hab
      refine (congrArg (fun F : Qc.{v} n ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h (adm_const hk0 hkm) 0)
          (xo h (adm_const hk0 hkm) (Fin.last (n + 2))) => F.app U
        ((castQ ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩ ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩
          h0 hT).app U ((dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab).app U y)))
        e).trans ?_
      exact congrArg (fun z : (Cube (Int (ULift.up.{v} a₁) (ULift.up b₁))).obj U =>
        (cf h (adm_const hk0 hkm) (SimplexCategory.δ j) (adm_δ j hj) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab ≫
          eqToHom (congrArg₂ (fun x y => EnrichedCategory.Hom (V := SSet.{v}) (xo h (adm_const hk0 hkm) x)
            (xo h (adm_const hk0 hkm) y)) h0 hT)).app U z) (rxG_castQ_dir j a₁ b₁ hab h0 hT y)
    rw [← Category.assoc, ← Category.assoc, Category.assoc (dir _ _ _ _), claim, Category.assoc, eqToHom_trans]
    exact Category.comp_id _

/-- **The filler**: the coherent `m`-simplex with the proper interval maps and `L`. -/
noncomputable def filler : EnrichedFunctor SSet.{v} (T.{v} (n + 2)) O := ofData _ _ (fillData h hk0 hkm L hL)

theorem filler_face (j : Fin (n + 3)) (hj : j ≠ k) :
    (hcNerve O).map (SimplexCategory.δ j).op (filler h hk0 hkm L hL) = Fφ h (SimplexCategory.δ j) (adm_δ j hj) := by
  refine eq_of_tmap (fun t => xo h (adm_const hk0 hkm) ((SimplexCategory.δ j).toOrderHom t.as.down)) (fun t => rfl)
    (Fφ_obj h (adm_const hk0 hkm) _ _) fun a' b' => ?_
  by_cases hab : a'.as ≤ b'.as
  · rw [← cancel_epi (cubeIso hab).inv]
    obtain ⟨⟨a₁⟩⟩ := a'
    obtain ⟨⟨b₁⟩⟩ := b'
    have e1 := toData_comp (SimplexCategory.δ j).toOrderHom.uliftMap (filler h hk0 hkm L hL) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab
    have e2 := toData_ofData_f (fillData h hk0 hkm L hL) ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩
      ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩ (mono_le _ hab)
    have e3 := fill_face_cube h hk0 hkm L hL j hj a₁ b₁ hab
    have L1 : (cubeIso hab).inv ≫ tmap
        ((SimplicialThickening.functor (SimplexCategory.δ j).toOrderHom.uliftMap).comp SSet.{v} (filler h hk0 hkm L hL))
        (fun t => xo h (adm_const hk0 hkm) ((SimplexCategory.δ j).toOrderHom t.as.down)) (fun t => rfl) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ =
        (toData _ O ((SimplicialThickening.functor (SimplexCategory.δ j).toOrderHom.uliftMap).comp SSet.{v}
          (filler h hk0 hkm L hL))).f ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab := by
      unfold tmap
      rw [← Category.assoc]
      exact Category.comp_id _
    exact L1.trans (e1.trans ((congrArg (fun x => dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up a₁⟩
      ⟨ULift.up b₁⟩ hab ≫ x) e2).trans e3))
  · exact hom_ext_of_empty (nerve_path_empty hab) _ _

omit h hk0 hkm in
lemma horn_ι_eq_hσ (j : Fin (n + 3)) (hj : j ≠ k) :
    horn.ι.{w} k j hj = hσ.{w} (SimplexCategory.δ j) (adm_δ j hj) := by
  rw [← cancel_mono (horn.{w} (n + 2) k).ι, horn.ι_ι, hσ_ι]
  rfl

/-- **The filler fills the horn.** -/
theorem filler_spec : (horn.{max u v} (n + 2) k).ι ≫
    SSet.yonedaEquiv.symm (show (hcNerve.{v, u} O) _⦋n + 2⦌ from filler h hk0 hkm L hL) = h := by
  apply horn.hom_ext
  intro j hj
  rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← Category.assoc, horn.ι_ι,
    show stdSimplex.δ j = stdSimplex.map (SimplexCategory.δ j) from rfl, ← SSet.yonedaEquiv_naturality,
    Equiv.apply_symm_apply, filler_face h hk0 hkm L hL j hj, horn_ι_eq_hσ.{max u v} j hj]
  rfl

end Horn

/-- **Inner horns of the coherent nerve fill from cube extensions**: every extension `L` of the
prescribed map on the cubical horn `H_k` yields a filler. -/
theorem inner_horn_filler {n : ℕ} {k : Fin (n + 3)} (h : (horn.{max u v} (n + 2) k : SSet.{max u v}) ⟶ hcNerve.{v, u} O)
    (hk0 : 0 < k) (hkm : k < Fin.last (n + 2))
    (L : Qc.{v} n ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h (adm_const hk0 hkm) 0) (xo h (adm_const hk0 hkm) (Fin.last (n + 2))))
    (hL : (hornK (kc hk0 hkm)).ι ≫ L = gH h hk0 hkm) :
    ∃ σ : Δ[n + 2] ⟶ hcNerve.{v, u} O, h = (horn.{max u v} (n + 2) k).ι ≫ σ :=
  ⟨_, (filler_spec h hk0 hkm L hL).symm⟩

/-- **The coherent nerve of a locally Kan simplicial category is a quasicategory.** -/
theorem hcNerve_quasicategory (hKan : ∀ a b : O, KanComplex (EnrichedCategory.Hom (V := SSet.{v}) a b)) :
    Quasicategory (hcNerve.{v, u} O) := by
  constructor
  intro n i σ₀ h0 hn
  have := hKan (xo σ₀ (adm_const h0 hn) 0) (xo σ₀ (adm_const h0 hn) (Fin.last (n + 2)))
  obtain ⟨L, hL⟩ := hornK_fill (kc h0 hn) (gH σ₀ h0 hn)
  exact inner_horn_filler σ₀ h0 hn L hL

/-- **For a simplicial category in Mathlib's sense, `SimplicialNerve C` is a quasicategory when all
hom simplicial sets are Kan.** -/
theorem simplicialNerve_quasicategory (C : Type u) [Category.{v} C] [SimplicialCategory C]
    (hKan : ∀ a b : C, KanComplex (EnrichedCategory.Hom (V := SSet.{v}) a b)) :
    Quasicategory (SimplicialNerve C) :=
  hcNerve_quasicategory hKan

end CoherentHorn

end StableAdams.SectionedFibrationClassification
