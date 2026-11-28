module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerFiller
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.FaceRestriction
import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.CubicalHorn

@[expose] public section

/-!
# Boundaries in the coherent nerve: the prescribed map on the cubical boundary

For a boundary `b : ∂Δ[m] → N_hc O` (`m ≥ 2`), every horn `Λ^k[m] ⊆ ∂Δ[m]` restricts `b`, and the
cube maps computed from the different restrictions agree definitionally (they read the same faces of
`b`). The inner-horn machinery for the various horns glues the prescribed map on
the whole cubical boundary `∂Q ⊆ (Δ[1])^{(0, m)}`: positive faces by composition of proper interval
maps, every negative face `t_w = 0` (including `w = 1`) by the face `δ_w` of `b`. Every extension of
it to the whole cube gives a coherent `m`-simplex whose boundary is exactly `b`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTrivialFibration.CohBd

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CubeNerve StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.CoherentHorn

universe v u w

lemma horn_le_bd {n : ℕ} (k : Fin (n + 3)) : horn.{w} (n + 2) k ≤ boundary (n + 2) := by
  rw [horn_eq_iSup, boundary_eq_iSup]
  exact iSup_le fun j => le_iSup_of_le j.1 le_rfl

/-- Every vertex lies in every horn of dimension `≥ 2`. -/
lemma adm_any {n : ℕ} (k a : Fin (n + 3)) : Adm k (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a) := by
  have : ∃ j : Fin (n + 3), j ∉ ({k, a} : Finset (Fin (n + 3))) := by
    by_contra H
    push Not at H
    have h1 : (Finset.univ : Finset (Fin (n + 3))) ⊆ {k, a} := fun j _ => H j
    have h2 := Finset.card_le_card h1
    rw [Finset.card_univ, Fintype.card_fin] at h2
    have h3 := Finset.card_insert_le k ({a} : Finset (Fin (n + 3)))
    rw [Finset.card_singleton] at h3
    omega
  obtain ⟨j, hj⟩ := this
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  exact ⟨j, hj.1, fun _ => fun e => hj.2 e.symm⟩

lemma zero_lt_one' {n : ℕ} : (0 : Fin (n + 3)) < 1 := by
  rw [Fin.lt_def]; simp

lemma one_lt_last {n : ℕ} : (1 : Fin (n + 3)) < Fin.last (n + 2) := by
  rw [Fin.lt_def]; simp

lemma one_ne_zero' {n : ℕ} : (1 : Fin (n + 3)) ≠ 0 := (ne_of_lt zero_lt_one').symm

lemma one_ne_last {n : ℕ} : (1 : Fin (n + 3)) ≠ Fin.last (n + 2) := ne_of_lt one_lt_last

lemma zero_lt_two' {n : ℕ} : (0 : Fin (n + 4)) < 2 := by
  rw [Fin.lt_def]; simp [Nat.mod_eq_of_lt (show 2 < n + 4 by omega)]

lemma two_lt_last {n : ℕ} : (2 : Fin (n + 4)) < Fin.last (n + 3) := by
  rw [Fin.lt_def]; simp [Nat.mod_eq_of_lt (show 2 < n + 4 by omega)]

lemma hσ_bd {n : ℕ} (k j : Fin (n + 3)) (hj : j ≠ k) :
    hσ.{w} (SimplexCategory.δ j) (adm_δ j hj) ≫ Subcomplex.homOfLE (horn_le_bd.{w} k) =
      boundary.ι j := by
  rw [← cancel_mono (boundary.{w} (n + 2)).ι]
  rfl

variable {O : Type u} [EnrichedCategory SSet.{v} O]

section Bd

variable {n : ℕ} (b : (boundary.{max u v} (n + 2) : SSet.{max u v}) ⟶ hcNerve.{v, u} O)

/-- The restriction of a boundary to the horn `Λ^k[m]`. -/
noncomputable abbrev hk (k : Fin (n + 3)) : (horn.{max u v} (n + 2) k : SSet.{max u v}) ⟶ hcNerve.{v, u} O :=
  Subcomplex.homOfLE (horn_le_bd.{max u v} k) ≫ b

/-- The objects of the boundary. -/
noncomputable abbrev xb (a : Fin (n + 3)) : O := xo (hk b 1) (adm_any 1) a

/-- The pieces of the cubical boundary: positive faces `t_c = 1` and all negative faces `t_w = 0`. -/
abbrev PieceB (n : ℕ) := Co.{v} n ⊕ Co.{v} n

/-- The face of a piece. -/
def pieceSubB : PieceB.{v} n → (Qc.{v} n).Subcomplex
  | .inl c => face c 1
  | .inr w => face w 0

/-- **The prescribed map on a piece of the boundary.** -/
noncomputable def pieceMapB : PieceB.{v} n → (Qc.{v} n ⟶
    EnrichedCategory.Hom (V := SSet.{v}) (xb b 0) (xb b (Fin.last (n + 2))))
  | .inl c => Mp (hk b 1) zero_lt_one' one_lt_last 0 c.1.down (Fin.last (n + 2)) c.2.1 c.2.2 (proper_zero c) (proper_top c)
  | .inr w => canG (hk b 0) (adm_any 0) (SimplexCategory.δ w.1.down) (adm_δ _ (co_ne_zero w)) (strictMono_δ _) 0
      (Fin.last (n + 2)) (pre _ 0 (zero_ne_co w)) (pre _ _ (top_ne_co w)) (pre_spec _ _ _) (pre_spec _ _ _)
      (pre_le _ _ _ _ _ (Fin.zero_le _))

lemma cst_ne {U : SimplexCategoryᵒᵖ} : cst.{v} 0 U ≠ cst 1 U := by
  intro hc
  have := congrArg (fun z => (stdSimplex.objEquiv z).toOrderHom 0) hc
  exact absurd (show (0 : Fin 2) = 1 from this) (by decide)

/-- The positive/negative agreement on the boundary. -/
lemma pos_neg_agree (c w : Co.{v} n) {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U)
    (hc : cv x c = cst 1 U) (hw : cv x w = cst 0 U) :
    (pieceMapB b (.inl c)).app U x = (pieceMapB b (.inr w)).app U x := by
  have hcw : c.1.down ≠ w.1.down := fun e => by
    have : c = w := Subtype.ext (ULift.ext e)
    rw [this, hw] at hc
    exact cst_ne hc
  have h0 := pre_spec w.1.down 0 (zero_ne_co w)
  have hcc := pre_spec w.1.down c.1.down hcw
  have ht := pre_spec w.1.down (Fin.last (n + 2)) (top_ne_co w)
  have l1 : pre w.1.down 0 (zero_ne_co w) < pre w.1.down c.1.down hcw :=
    (Fin.strictMono_succAbove w.1.down).lt_iff_lt.1 (by rw [h0, hcc]; exact c.2.1)
  have l2 : pre w.1.down c.1.down hcw < pre w.1.down (Fin.last (n + 2)) (top_ne_co w) :=
    (Fin.strictMono_succAbove w.1.down).lt_iff_lt.1 (by rw [hcc, ht]; exact c.2.2)
  by_cases hw1 : w.1.down = 1
  · -- the face `δ_1` is not in the horn `Λ^1`; compute in the inner horn `Λ^2` (`m ≥ 3`)
    cases n with
    | zero =>
      exfalso
      apply hcw
      have hc1 : c.1.down = 1 := by
        have a1 := c.2.1; have a2 := c.2.2
        change (0 : Fin 3) < c.1.down at a1
        change c.1.down < Fin.last 2 at a2
        rw [Fin.lt_def] at a1 a2
        apply Fin.ext; simp at a1 a2 ⊢; omega
      rw [hc1, hw1]
    | succ n =>
      have h21 : w.1.down ≠ 2 := by
        rw [hw1]; intro e; have := congrArg Fin.val e; simp at this
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      exact Mp_canG_agree' (hk b 2) zero_lt_two' two_lt_last 0 c.1.down (Fin.last (n + 3)) w.1.down h21 _ _ _
        h0 hcc ht l1 l2 c.2.1 c.2.2 (proper_zero c) (proper_top c) _ x hc (fun _ => hw)
  · exact Mp_canG_agree' (hk b 1) zero_lt_one' one_lt_last 0 c.1.down (Fin.last (n + 2)) w.1.down hw1 _ _ _
      h0 hcc ht l1 l2 c.2.1 c.2.2 (proper_zero c) (proper_top c) _ x hc (fun _ => hw)

lemma pieceMapB_agree (p p' : PieceB.{v} n) {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U)
    (hp : x ∈ (pieceSubB p).obj U) (hp' : x ∈ (pieceSubB p').obj U) :
    (pieceMapB b p).app U x = (pieceMapB b p').app U x := by
  rcases p with c | w <;> rcases p' with c' | w'
  · rcases lt_trichotomy c.1.down c'.1.down with hlt | heq | hlt
    · exact Mp_agree (hk b 1) zero_lt_one' one_lt_last 0 c.1.down c'.1.down (Fin.last (n + 2)) c.2.1 hlt c'.2.2
        _ _ _ _ x hp hp'
    · obtain rfl : c = c' := Subtype.ext (ULift.ext heq)
      rfl
    · exact (Mp_agree (hk b 1) zero_lt_one' one_lt_last 0 c'.1.down c.1.down (Fin.last (n + 2)) c'.2.1 hlt c.2.2
        _ _ _ _ x hp' hp).symm
  · exact pos_neg_agree b c w' x hp hp'
  · exact (pos_neg_agree b c' w x hp' hp).symm
  · exact canG_neg_agree (hk b 0) (adm_any 0) _ _ (co_ne_zero w) (co_ne_zero w') 0 (Fin.last (n + 2)) _ _ _ _
      (pre_spec _ _ _) (pre_spec _ _ _) (pre_spec _ _ _) (pre_spec _ _ _) _ _ x (fun s hs => by
        rcases hs with hs | hs
        · have : s = w := Subtype.ext (ULift.ext hs)
          rw [this]; exact hp
        · have : s = w' := Subtype.ext (ULift.ext hs)
          rw [this]; exact hp')

lemma mem_bd_iff_piece {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U) :
    x ∈ (bd (Co.{v} n)).obj U ↔ ∃ p : PieceB.{v} n, x ∈ (pieceSubB p).obj U := by
  rw [mem_bd]
  constructor
  · rintro ⟨w, ε, hw⟩
    by_cases hε : ε = 1
    · subst hε; exact ⟨.inl w, hw⟩
    · have : ε = 0 := by omega
      subst this; exact ⟨.inr w, hw⟩
  · rintro ⟨p, hp⟩
    rcases p with c | w
    · exact ⟨c, 1, hp⟩
    · exact ⟨w, 0, hp⟩

/-- **The prescribed map on the cubical boundary** `∂Q → C(x_0, x_m)`. -/
noncomputable def gB : ((bd (Co.{v} n) : (Qc.{v} n).Subcomplex) : SSet.{v}) ⟶
    EnrichedCategory.Hom (V := SSet.{v}) (xb b 0) (xb b (Fin.last (n + 2))) where
  app U := ↾fun x => (pieceMapB b ((mem_bd_iff_piece x.1).1 x.2).choose).app U x.1
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun x => by
    have hx := ((mem_bd_iff_piece x.1).1 x.2).choose_spec
    have hx' := ((mem_bd_iff_piece ((Qc.{v} n).map θ x.1)).1 ((bd (Co.{v} n)).map θ x.2)).choose_spec
    exact (pieceMapB_agree b _ _ _ hx' ((pieceSubB _).map θ hx)).trans
      (NatTrans.naturality_apply (pieceMapB b ((mem_bd_iff_piece x.1).1 x.2).choose) θ x.1)

lemma gB_app (p : PieceB.{v} n) {U : SimplexCategoryᵒᵖ} (x : ((bd (Co.{v} n) : (Qc.{v} n).Subcomplex) : SSet.{v}).obj U)
    (hp : x.1 ∈ (pieceSubB p).obj U) : (gB b).app U x = (pieceMapB b p).app U x.1 :=
  pieceMapB_agree b _ _ _ ((mem_bd_iff_piece x.1).1 x.2).choose_spec hp

/-! ### Fillers -/

variable (L : Qc.{v} n ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xb b 0) (xb b (Fin.last (n + 2))))
  (hL : (bd (Co.{v} n)).ι ≫ L = gB b)

include hL in
lemma LB_app (p : PieceB.{v} n) {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U)
    (hp : x ∈ (pieceSubB p).obj U) : L.app U x = (pieceMapB b p).app U x := by
  have hx : x ∈ (bd (Co.{v} n)).obj U := (mem_bd_iff_piece x).2 ⟨p, hp⟩
  have := ConcreteCategory.congr_hom (NatTrans.congr_app hL U) ⟨x, hx⟩
  exact this.trans (gB_app b p ⟨x, hx⟩ hp)

include hL in
lemma hL_horn : (hornK (kc (n := n) (zero_lt_one' (n := n)) one_lt_last)).ι ≫ L =
    gH (hk b 1) zero_lt_one' one_lt_last := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨p, hp⟩ := (mem_hornK_iff_piece zero_lt_one' one_lt_last x.1).1 x.2
  refine Eq.trans ?_ (gH_app (hk b 1) zero_lt_one' one_lt_last p x hp).symm
  change L.app U x.1 = _
  rcases p with c | w
  · exact LB_app b L hL (.inl c) x.1 hp
  · exact LB_app b L hL (.inr w.1) x.1 hp

/-- **The boundary filler**: the coherent `m`-simplex with the proper interval maps and `L`. -/
noncomputable def fillerB : EnrichedFunctor SSet.{v} (T.{v} (n + 2)) O :=
  filler (hk b 1) zero_lt_one' one_lt_last L (hL_horn b L hL)

lemma fillerB_obj (t : T.{v} (n + 2)) : (fillerB b L hL).obj t = xb b t.as.down := rfl

include hL in
/-- **The face `δ_1` of the filler**, on cube maps. -/
lemma fill_face_cube_one (a₁ b₁ : Fin (n + 2)) (hab : a₁ ≤ b₁) :
    dir (SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab ≫
      (fillData (hk b 1) zero_lt_one' one_lt_last L (hL_horn b L hL)).f
        ⟨(SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩
        ⟨(SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩
        (mono_le (SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap hab) =
      cf (hk b 0) (adm_any 0) (SimplexCategory.δ 1) (adm_δ 1 one_ne_zero') ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab := by
  classical
  by_cases hp : Proper ((1 : Fin (n + 3)).succAbove a₁) ((1 : Fin (n + 3)).succAbove b₁)
  · have hp' : Proper ((SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap (ULift.up.{v} a₁)).down
        ((SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap (ULift.up.{v} b₁)).down := hp
    dsimp only [fillData]
    rw [dite_eq_left hp']
    have hmab := (Fin.strictMono_succAbove (1 : Fin (n + 3))).monotone hab
    by_cases hj : j₀ ((1 : Fin (n + 3)).succAbove a₁) = 0
    · have hjK : j₀ ((1 : Fin (n + 3)).succAbove a₁) ≠ Fin.last (n + 2) := by
        rw [hj]; exact (Fin.last_pos).ne
      exact face_dir (hk b (Fin.last (n + 2))) (adm_any _) 1 (j₀ ((1 : Fin (n + 3)).succAbove a₁)) one_ne_last hjK
        a₁ b₁ hab (j₀_not_inside _ _) _ _ (pre_spec _ _ (ne_j₀_left _)) (pre_spec _ _ (ne_j₀_right hmab hp))
        (pre_le _ _ _ _ _ hmab)
    · exact face_dir (hk b 0) (adm_any _) 1 (j₀ ((1 : Fin (n + 3)).succAbove a₁)) one_ne_zero' hj
        a₁ b₁ hab (j₀_not_inside _ _) _ _ (pre_spec _ _ (ne_j₀_left _)) (pre_spec _ _ (ne_j₀_right hmab hp))
        (pre_le _ _ _ _ _ hmab)
  · obtain ⟨h0, hT⟩ := not_proper hp
    have hp' : ¬ Proper ((SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap (ULift.up.{v} a₁)).down
        ((SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap (ULift.up.{v} b₁)).down := hp
    dsimp only [fillData]
    rw [dite_eq_right hp']
    let jc : Co.{v} n := ⟨ULift.up 1, zero_lt_one', one_lt_last⟩
    have claim : dir (SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab ≫
        castQ ⟨(SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩
          ⟨(SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩ h0 hT ≫ L =
        cf (hk b 0) (adm_any 0) (SimplexCategory.δ 1) (adm_δ 1 one_ne_zero') ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab ≫
          eqToHom (congrArg₂ (fun x y => EnrichedCategory.Hom (V := SSet.{v}) (xb b x) (xb b y)) h0 hT) := by
      refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => ?_)
      have hmem : (castQ ⟨(SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩
          ⟨(SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩ h0 hT).app U
            ((dir (SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab).app U y) ∈
          (pieceSubB (.inr jc)).obj U :=
        dir_val_notMem (SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab y
          ⟨ULift.up 1, by change (1 : Fin (n + 3)).succAbove a₁ < 1; rw [h0]; exact zero_lt_one',
            by change (1 : Fin (n + 3)) < (1 : Fin (n + 3)).succAbove b₁; rw [hT]; exact one_lt_last⟩
          (fun (t : ULift.{v} (Fin (n + 2))) e => Fin.succAbove_ne 1 t.down (congrArg ULift.down e))
      refine (LB_app b L hL _ _ hmem).trans ?_
      have e := canG_preimage (hk b 0) (adm_any 0) (SimplexCategory.δ (1 : Fin (n + 3))) (adm_δ 1 (co_ne_zero jc))
        (strictMono_δ 1) 0 (Fin.last (n + 2)) _ _ a₁ b₁ (pre_spec _ _ (zero_ne_co jc)) (pre_spec _ _ (top_ne_co jc)) h0 hT
        (pre_le _ _ _ _ _ (Fin.zero_le _)) hab
      refine (congrArg (fun F : Qc.{v} n ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xb b 0) (xb b (Fin.last (n + 2))) =>
          F.app U ((castQ ⟨(SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩
            ⟨(SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩ h0 hT).app U
              ((dir (SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab).app U y)))
        e).trans ?_
      exact congrArg (fun z : (Cube (Int (ULift.up.{v} a₁) (ULift.up b₁))).obj U =>
        (cf (hk b 0) (adm_any 0) (SimplexCategory.δ 1) (adm_δ 1 one_ne_zero') ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab ≫
          eqToHom (congrArg₂ (fun x y => EnrichedCategory.Hom (V := SSet.{v}) (xb b x) (xb b y)) h0 hT)).app U z)
        (rxG_castQ_dir 1 a₁ b₁ hab h0 hT y)
    rw [← Category.assoc, ← Category.assoc, Category.assoc (dir _ _ _ _), claim, Category.assoc]
    erw [eqToHom_trans, eqToHom_refl]
    exact Category.comp_id _

theorem fillerB_face_one :
    (hcNerve O).map (SimplexCategory.δ (1 : Fin (n + 3))).op (fillerB b L hL) =
      Fφ (hk b 0) (SimplexCategory.δ 1) (adm_δ 1 one_ne_zero') := by
  refine eq_of_tmap (fun t => xb b ((SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom t.as.down)) (fun t => rfl)
    (Fφ_obj (hk b 0) (adm_any 0) _ _) fun a' b' => ?_
  by_cases hab : a'.as ≤ b'.as
  · rw [← cancel_epi (cubeIso hab).inv]
    obtain ⟨⟨a₁⟩⟩ := a'
    obtain ⟨⟨b₁⟩⟩ := b'
    have e1 := toData_comp (SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap (fillerB b L hL)
      ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab
    have e2 := toData_ofData_f (fillData (hk b 1) zero_lt_one' one_lt_last L (hL_horn b L hL))
      ⟨(SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩
      ⟨(SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩ (mono_le _ hab)
    have e3 := fill_face_cube_one b L hL a₁ b₁ hab
    have L1 : (cubeIso hab).inv ≫ tmap
        ((SimplicialThickening.functor (SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap).comp SSet.{v}
          (fillerB b L hL))
        (fun t => xb b ((SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom t.as.down)) (fun t => rfl)
          ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ =
        (toData _ O ((SimplicialThickening.functor (SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap).comp
          SSet.{v} (fillerB b L hL))).f ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab := by
      unfold tmap
      rw [← Category.assoc]
      exact Category.comp_id _
    exact L1.trans (e1.trans ((congrArg (fun x => dir (SimplexCategory.δ (1 : Fin (n + 3))).toOrderHom.uliftMap
      ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab ≫ x) e2).trans e3))
  · exact hom_ext_of_empty (nerve_path_empty hab) _ _

lemma bd_face (k j : Fin (n + 3)) (hj : j ≠ k) :
    boundary.ι j ≫ b = SSet.yonedaEquiv.symm (Fφ (hk b k) (SimplexCategory.δ j) (adm_δ j hj)) := by
  rw [Fφ, Equiv.symm_apply_apply, ← Category.assoc, hσ_bd.{max u v} k j hj]

/-- The filler as a simplex of the coherent nerve. -/
noncomputable def fillerS : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O :=
  SSet.yonedaEquiv.symm (fillerB b L hL)

lemma yonedaEquiv_fillerS : SSet.yonedaEquiv (fillerS b L hL) = fillerB b L hL :=
  Equiv.apply_symm_apply _ _

/-- **The filler fills the boundary.** -/
theorem fillerB_spec : (boundary.{max u v} (n + 2)).ι ≫ fillerS b L hL = b := by
  apply boundary.hom_ext
  intro j
  apply SSet.yonedaEquiv.injective
  rw [boundary.ι_ι_assoc, show stdSimplex.δ j = stdSimplex.map (SimplexCategory.δ j) from rfl,
    ← SSet.yonedaEquiv_naturality, yonedaEquiv_fillerS]
  by_cases hj : j = 1
  · subst hj
    rw [bd_face b 0 1 one_ne_zero']
    exact (fillerB_face_one b L hL).trans (Equiv.apply_symm_apply _ _).symm
  · rw [bd_face b 1 j hj]
    exact (filler_face (hk b 1) zero_lt_one' one_lt_last L (hL_horn b L hL) j hj).trans
      (Equiv.apply_symm_apply _ _).symm

end Bd

end StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTrivialFibration.CohBd
