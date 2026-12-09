module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.CubicalHornPieces
public import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.CubeFaces
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Horns in the coherent nerve: the prescribed map on the cubical horn

The pieces of `H_k ⊆ (Δ[1])^{(0, m)}` and their pairwise agreement, giving the prescribed map
`H_k → C(x_0, x_m)` of an inner horn.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentHorn

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

section Horn

variable {n : ℕ} {k : Fin (n + 3)} (h : (horn.{max u v} (n + 2) k : SSet.{max u v}) ⟶ hcNerve.{v, u} O)
  (hk0 : 0 < k) (hkm : k < Fin.last (n + 2))
  (hv : ∀ a : Fin (n + 3), Adm k (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a))

lemma Mp_canG_agree' (a c b : Fin (n + 3)) (w : Fin (n + 3)) (hw : w ≠ k) (a' c' b' : Fin (n + 2))
    (ha : w.succAbove a' = a) (hc : w.succAbove c' = c) (hb : w.succAbove b' = b) (h₁ : a' < c') (h₂ : c' < b')
    (hac : a < c) (hcb : c < b) (hp₁ : Proper a c) (hp₂ : Proper c b) (hab' : a' ≤ b') {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int (ULift.up.{v} a) (ULift.up b))).obj U) (hxc : cv x ⟨ULift.up c, hac, hcb⟩ = cst 1 U)
    (hxw : ∀ hh : a < w ∧ w < b, cv x ⟨ULift.up w, hh.1, hh.2⟩ = cst 0 U) :
    (Mp h hk0 hkm a c b hac hcb hp₁ hp₂).app U x =
      (canG h (adm_const hk0 hkm) (SimplexCategory.δ w) (adm_δ w hw) (strictMono_δ w) a b a' b' ha hb hab').app U x := by
  subst ha hc hb
  exact Mp_canG_agree h hk0 hkm w hw a' c' b' h₁ h₂ hp₁ hp₂ x hxc hxw

lemma canG_neg_agree_lt (w₁ w₂ : Fin (n + 3)) (hw₁ : w₁ ≠ k) (hw₂ : w₂ ≠ k) (hlt : w₁ < w₂) (a b : Fin (n + 3))
    (a₁ b₁ a₂ b₂ : Fin (n + 2)) (ha₁ : w₁.succAbove a₁ = a) (hb₁ : w₁.succAbove b₁ = b)
    (ha₂ : w₂.succAbove a₂ = a) (hb₂ : w₂.succAbove b₂ = b) (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int (ULift.up.{v} a) (ULift.up b))).obj U)
    (hx : ∀ s : Int (ULift.up.{v} a) (ULift.up b), (s.1.down = w₁ ∨ s.1.down = w₂) → cv x s = cst 0 U) :
    (canG h hv (SimplexCategory.δ w₁) (adm_δ w₁ hw₁) (strictMono_δ w₁) a b a₁ b₁ ha₁ hb₁ hab₁).app U x =
      (canG h hv (SimplexCategory.δ w₂) (adm_δ w₂ hw₂) (strictMono_δ w₂) a b a₂ b₂ ha₂ hb₂ hab₂).app U x := by
  obtain ⟨I, rfl⟩ : ∃ I : Fin (n + 2), w₁ = I.castSucc := ⟨w₁.castPred (Fin.ne_last_of_lt hlt), by simp⟩
  obtain ⟨J, rfl⟩ : ∃ J : Fin (n + 2), w₂ = J.succ := ⟨w₂.pred (Fin.ne_zero_of_lt hlt), by simp⟩
  have hIJ : I ≤ J := Fin.castSucc_lt_succ_iff.1 hlt
  have e₁J : I.castSucc.succAbove J = J.succ := Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hIJ)
  have ha₁J : a₁ ≠ J := fun e => by
    have := ha₁; rw [e, e₁J] at this
    exact Fin.succAbove_ne J.succ a₂ (ha₂.trans this.symm)
  have hb₁J : b₁ ≠ J := fun e => by
    have := hb₁; rw [e, e₁J] at this
    exact Fin.succAbove_ne J.succ b₂ (hb₂.trans this.symm)
  obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq ha₁J
  obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hb₁J
  have hcd : c ≤ d := (Fin.strictMono_succAbove J).le_iff_le.1 hab₁
  subst ha₁ hb₁
  have hχ := SimplexCategory.δ_comp_δ (n := n) hIJ
  have ha : (SimplexCategory.δ J.succ).toOrderHom ((SimplexCategory.δ I).toOrderHom c) =
      (SimplexCategory.δ J ≫ SimplexCategory.δ I.castSucc).toOrderHom c :=
    congrArg (fun f : ⦋n⦌ ⟶ ⦋n + 2⦌ => f.toOrderHom c) hχ
  have hb : (SimplexCategory.δ J.succ).toOrderHom ((SimplexCategory.δ I).toOrderHom d) =
      (SimplexCategory.δ J ≫ SimplexCategory.δ I.castSucc).toOrderHom d :=
    congrArg (fun f : ⦋n⦌ ⟶ ⦋n + 2⦌ => f.toOrderHom d) hχ
  rw [canG_preimage h hv (SimplexCategory.δ J.succ) (adm_δ _ hw₂) (strictMono_δ _) _ _ a₂ b₂
    ((SimplexCategory.δ I).toOrderHom c) ((SimplexCategory.δ I).toOrderHom d) ha₂ hb₂ ha hb hab₂
    ((strictMono_δ I).monotone hcd)]
  exact NN_aux h hv _ _ hw₁ hw₂ (SimplexCategory.δ I) (SimplexCategory.δ J) (strictMono_δ I) (strictMono_δ J)
    hχ J (fun s hs => Fin.exists_succAbove_eq hs) e₁J c d hcd x hx ha hb

/-- **Two negative pieces agree.** -/
lemma canG_neg_agree (w₁ w₂ : Fin (n + 3)) (hw₁ : w₁ ≠ k) (hw₂ : w₂ ≠ k) (a b : Fin (n + 3))
    (a₁ b₁ a₂ b₂ : Fin (n + 2)) (ha₁ : w₁.succAbove a₁ = a) (hb₁ : w₁.succAbove b₁ = b)
    (ha₂ : w₂.succAbove a₂ = a) (hb₂ : w₂.succAbove b₂ = b) (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int (ULift.up.{v} a) (ULift.up b))).obj U)
    (hx : ∀ s : Int (ULift.up.{v} a) (ULift.up b), (s.1.down = w₁ ∨ s.1.down = w₂) → cv x s = cst 0 U) :
    (canG h hv (SimplexCategory.δ w₁) (adm_δ w₁ hw₁) (strictMono_δ w₁) a b a₁ b₁ ha₁ hb₁ hab₁).app U x =
      (canG h hv (SimplexCategory.δ w₂) (adm_δ w₂ hw₂) (strictMono_δ w₂) a b a₂ b₂ ha₂ hb₂ hab₂).app U x := by
  rcases lt_trichotomy w₁ w₂ with hlt | rfl | hlt
  · exact canG_neg_agree_lt h hv w₁ w₂ hw₁ hw₂ hlt a b a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hab₁ hab₂ x hx
  · rw [canG_preimage h hv (SimplexCategory.δ w₁) (adm_δ w₁ hw₁) (strictMono_δ w₁) a b a₁ b₁ a₂ b₂
      ha₁ hb₁ ha₂ hb₂ hab₁ hab₂]
  · exact (canG_neg_agree_lt h hv w₂ w₁ hw₂ hw₁ hlt a b a₂ b₂ a₁ b₁ ha₂ hb₂ ha₁ hb₁ hab₂ hab₁ x
      (fun s hs => hx s hs.symm)).symm

/-! ### The pieces of the cubical horn of `(Δ[1])^{(0, m)}` -/

/-- The coordinates of the cube of `(0, m)`. -/
abbrev Co (n : ℕ) : Type v := Int (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up (Fin.last (n + 2)))

/-- The cube `(Δ[1])^{(0, m)}`. -/
abbrev Qc (n : ℕ) : SSet.{v} := Cube (Co.{v} n)

/-- The coordinate `k`. -/
def kc : Co.{v} n := ⟨ULift.up k, hk0, hkm⟩

lemma down_ne_k {w : Co.{v} n} (hw : w ≠ kc hk0 hkm) : w.1.down ≠ k := fun e => hw (Subtype.ext (ULift.ext e))

lemma co_ne_zero (w : Co.{v} n) : w.1.down ≠ 0 := fun e => (ne_of_lt w.2.1) (ULift.ext e.symm)

lemma co_ne_top (w : Co.{v} n) : w.1.down ≠ Fin.last (n + 2) := fun e => (ne_of_lt w.2.2) (ULift.ext e)

lemma proper_zero (c : Co.{v} n) : Proper (0 : Fin (n + 3)) c.1.down := fun hh => co_ne_top c hh.2

lemma proper_top (c : Co.{v} n) : Proper c.1.down (Fin.last (n + 2)) := fun hh => co_ne_zero c hh.1

lemma zero_ne_co (w : Co.{v} n) : (0 : Fin (n + 3)) ≠ w.1.down := (co_ne_zero w).symm

lemma top_ne_co (w : Co.{v} n) : Fin.last (n + 2) ≠ w.1.down := (co_ne_top w).symm

/-- The pieces of `H_k`: positive faces `t_c = 1`, negative faces `t_w = 0` with `w ≠ k`. -/
abbrev Piece := Co.{v} n ⊕ {w : Co.{v} n // w ≠ kc hk0 hkm}

/-- The face of a piece. -/
def pieceSub : Piece hk0 hkm → (Qc.{v} n).Subcomplex
  | .inl c => face c 1
  | .inr w => face w.1 0

/-- **The prescribed map on a piece.** -/
noncomputable def pieceMap : Piece hk0 hkm → (Qc.{v} n ⟶
    EnrichedCategory.Hom (V := SSet.{v}) (xo h (adm_const hk0 hkm) 0) (xo h (adm_const hk0 hkm) (Fin.last (n + 2))))
  | .inl c => Mp h hk0 hkm 0 c.1.down (Fin.last (n + 2)) c.2.1 c.2.2 (proper_zero c) (proper_top c)
  | .inr w => canG h (adm_const hk0 hkm) (SimplexCategory.δ w.1.1.down) (adm_δ _ (down_ne_k hk0 hkm w.2)) (strictMono_δ _) 0
      (Fin.last (n + 2)) (pre _ 0 (zero_ne_co w.1)) (pre _ _ (top_ne_co w.1)) (pre_spec _ _ _) (pre_spec _ _ _)
      (pre_le _ _ _ _ _ (Fin.zero_le _))

lemma pieceMap_agree (p p' : Piece hk0 hkm) {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U)
    (hp : x ∈ (pieceSub hk0 hkm p).obj U) (hp' : x ∈ (pieceSub hk0 hkm p').obj U) :
    (pieceMap h hk0 hkm p).app U x = (pieceMap h hk0 hkm p').app U x := by
  have key : ∀ (c : Co.{v} n) (w : {w : Co.{v} n // w ≠ kc hk0 hkm}), cv x c = cst 1 U → cv x w.1 = cst 0 U →
      (pieceMap h hk0 hkm (.inl c)).app U x = (pieceMap h hk0 hkm (.inr w)).app U x := by
    intro c w hc hw
    have hcw : c.1.down ≠ w.1.1.down := fun e => by
      have : c = w.1 := Subtype.ext (ULift.ext e)
      rw [this, hw] at hc
      have := congrArg (fun z => (stdSimplex.objEquiv z).toOrderHom 0) hc
      exact absurd (show (0 : Fin 2) = 1 from this) (by decide)
    have h0 := pre_spec w.1.1.down 0 (zero_ne_co w.1)
    have hcc := pre_spec w.1.1.down c.1.down hcw
    have ht := pre_spec w.1.1.down (Fin.last (n + 2)) (top_ne_co w.1)
    exact Mp_canG_agree' h hk0 hkm 0 c.1.down (Fin.last (n + 2)) w.1.1.down (down_ne_k hk0 hkm w.2) _ _ _ h0 hcc ht
      ((Fin.strictMono_succAbove _).lt_iff_lt.1 (by rw [h0, hcc]; exact c.2.1))
      ((Fin.strictMono_succAbove _).lt_iff_lt.1 (by rw [hcc, ht]; exact c.2.2))
      c.2.1 c.2.2 (proper_zero c) (proper_top c) _ x hc (fun hh => hw)
  rcases p with c | w <;> rcases p' with c' | w'
  · rcases lt_trichotomy c.1.down c'.1.down with hlt | heq | hlt
    · exact Mp_agree h hk0 hkm 0 c.1.down c'.1.down (Fin.last (n + 2)) c.2.1 hlt c'.2.2 _ _ _ _ x hp hp'
    · obtain rfl : c = c' := Subtype.ext (ULift.ext heq)
      rfl
    · exact (Mp_agree h hk0 hkm 0 c'.1.down c.1.down (Fin.last (n + 2)) c'.2.1 hlt c.2.2 _ _ _ _ x hp' hp).symm
  · exact key c w' hp hp'
  · exact (key c' w hp' hp).symm
  · exact canG_neg_agree h (adm_const hk0 hkm) _ _ (down_ne_k hk0 hkm w.2) (down_ne_k hk0 hkm w'.2) 0 (Fin.last (n + 2)) _ _ _ _
      (pre_spec _ _ _) (pre_spec _ _ _) (pre_spec _ _ _) (pre_spec _ _ _) _ _ x (fun s hs => by
        rcases hs with hs | hs
        · have : s = w.1 := Subtype.ext (ULift.ext hs)
          rw [this]; exact hp
        · have : s = w'.1 := Subtype.ext (ULift.ext hs)
          rw [this]; exact hp')

lemma mem_hornK_iff_piece {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U) :
    x ∈ (hornK (kc hk0 hkm)).obj U ↔ ∃ p : Piece hk0 hkm, x ∈ (pieceSub hk0 hkm p).obj U := by
  rw [mem_hornK]
  constructor
  · rintro (⟨w, hw⟩ | ⟨w, hwk, hw⟩)
    · exact ⟨.inl w, hw⟩
    · exact ⟨.inr ⟨w, hwk⟩, hw⟩
  · rintro ⟨p, hp⟩
    rcases p with c | w
    · exact Or.inl ⟨c, hp⟩
    · exact Or.inr ⟨w.1, w.2, hp⟩

/-- **The prescribed map on the cubical horn** `H_k → C(x_0, x_m)`. -/
noncomputable def gH : ((hornK (kc hk0 hkm) : (Qc.{v} n).Subcomplex) : SSet.{v}) ⟶
    EnrichedCategory.Hom (V := SSet.{v}) (xo h (adm_const hk0 hkm) 0) (xo h (adm_const hk0 hkm) (Fin.last (n + 2))) where
  app U := ↾fun x => (pieceMap h hk0 hkm ((mem_hornK_iff_piece hk0 hkm x.1).1 x.2).choose).app U x.1
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun x => by
    have hx := ((mem_hornK_iff_piece hk0 hkm x.1).1 x.2).choose_spec
    have hx' := ((mem_hornK_iff_piece hk0 hkm ((Qc.{v} n).map θ x.1)).1 ((hornK (kc hk0 hkm)).map θ x.2)).choose_spec
    exact (pieceMap_agree h hk0 hkm _ _ _ hx' ((pieceSub hk0 hkm _).map θ hx)).trans
      (NatTrans.naturality_apply (pieceMap h hk0 hkm ((mem_hornK_iff_piece hk0 hkm x.1).1 x.2).choose) θ x.1)

lemma gH_app (p : Piece hk0 hkm) {U : SimplexCategoryᵒᵖ} (x : ((hornK (kc hk0 hkm) : (Qc.{v} n).Subcomplex) : SSet.{v}).obj U)
    (hp : x.1 ∈ (pieceSub hk0 hkm p).obj U) : (gH h hk0 hkm).app U x = (pieceMap h hk0 hkm p).app U x.1 :=
  pieceMap_agree h hk0 hkm _ _ _ ((mem_hornK_iff_piece hk0 hkm x.1).1 x.2).choose_spec hp

end Horn

end CoherentHorn

end StableAdams.SectionedFibrationClassification
