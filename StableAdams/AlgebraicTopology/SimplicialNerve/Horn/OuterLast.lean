module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.FaceThroughInterval
public import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.CubicalHorn
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.FaceRestriction
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.OuterFirst

@[expose] public section

/-!
# Outer horns in the coherent nerve: the horn missing `m`

For a horn `Λ^m[m] → N_hc C` (`m ≥ 2`), the only intervals not contained in an included face are
`[0, m - 1]` and `[0, m]`. The known data are a map `g₁` on the boundary of the cube of `[0, m - 1]`
and a map `g₀` on the open box `(Q × {0}) ∪ (∂Q × Δ[1])` of the cube of `[0, m]` (splitting off
`t_{m-1}`), whose top boundary is the postcomposition of `g₁` with `f_{m-1, m}`. Every filler has these
restrictions, and conversely every pair of extensions compatible on the top face is the pair of maps
of a filler.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentHorn

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

section Arith

variable {n : ℕ}

/-- The vertex `m - 1`. -/
def pn (n : ℕ) : Fin (n + 3) := ⟨n + 1, by omega⟩

lemma val_pn : ((pn n : Fin (n + 3)) : ℕ) = n + 1 := rfl

lemma zero_lt_pn : (0 : Fin (n + 3)) < pn n := by rw [Fin.lt_def]; simp [val_pn]

lemma pn_lt_last : pn n < Fin.last (n + 2) := by rw [Fin.lt_def]; simp [val_pn]

lemma pn_ne_last : pn n ≠ Fin.last (n + 2) := ne_of_lt pn_lt_last

lemma contL_of_lt {a b : Fin (n + 3)} (hb : b < pn n) (hab : a ≤ b) : Cont (Fin.last (n + 2)) a b := by
  have vp := val_pn (n := n)
  refine ⟨pn n, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_last, not_and, not_lt] at hb hab vp ⊢ <;>
    omega

lemma contL_of_pos {a b : Fin (n + 3)} (ha : 0 < a) (hab : a ≤ b) : Cont (Fin.last (n + 2)) a b := by
  refine ⟨0, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_zero, Fin.val_last, not_and, not_lt] at ha hab ⊢ <;>
    omega

lemma contL_self (a : Fin (n + 3)) : Cont (Fin.last (n + 2)) a a := by
  by_cases ha : 0 < a
  · exact contL_of_pos ha le_rfl
  · have : a = 0 := le_antisymm (not_lt.1 ha) (Fin.zero_le _)
    subst this
    exact contL_of_lt zero_lt_pn le_rfl

lemma not_contL {a b : Fin (n + 3)} (hab : a ≤ b) (hc : ¬ Cont (Fin.last (n + 2)) a b) :
    a = 0 ∧ (b = pn n ∨ b = Fin.last (n + 2)) := by
  have ha : a = 0 := by
    by_contra ha
    exact hc (contL_of_pos (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm ha)) hab)
  refine ⟨ha, ?_⟩
  by_contra hb
  push Not at hb
  have vp := val_pn (n := n)
  refine hc (contL_of_lt ?_ hab)
  have hbl := Fin.le_last b
  simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_last] at hb vp hbl ⊢
  omega

/-- **The intervals not contained in an included face of `Λ^m[m]` are `[0, m - 1]` and `[0, m]`.** -/
lemma contL_iff {a b : Fin (n + 3)} (hab : a ≤ b) :
    Cont (Fin.last (n + 2)) a b ↔ ¬ (a = 0 ∧ (b = pn n ∨ b = Fin.last (n + 2))) := by
  constructor
  · rintro ⟨j, hjl, hin, ha, hb⟩ ⟨rfl, hbb⟩
    have vp := val_pn (n := n)
    have hjle := Fin.le_last j
    rcases hbb with rfl | rfl <;>
      simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_last, Fin.val_zero, not_and, not_lt] at hjl hin ha hb vp hjle <;>
      omega
  · intro hn
    by_contra hc
    exact hn (not_contL hab hc)

lemma not_contL_zero_pn : ¬ Cont (Fin.last (n + 2)) 0 (pn n) :=
  fun hc => (contL_iff zero_lt_pn.le).1 hc ⟨rfl, Or.inl rfl⟩

lemma not_contL_zero_last : ¬ Cont (Fin.last (n + 2)) 0 (Fin.last (n + 2)) :=
  fun hc => (contL_iff (Fin.zero_le _)).1 hc ⟨rfl, Or.inr rfl⟩

lemma contL_pn_last : Cont (Fin.last (n + 2)) (pn n) (Fin.last (n + 2)) := contL_of_pos zero_lt_pn pn_lt_last.le

end Arith

section Last

variable {n : ℕ} (h : (horn.{max u v} (n + 2) (Fin.last (n + 2)) : SSet.{max u v}) ⟶ hcNerve.{v, u} O)

/-- The vertices of the horn missing `m` lie in included faces. -/
lemma hvL (n : ℕ) : ∀ a : Fin (n + 3), Adm (Fin.last (n + 2)) (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a) :=
  adm_const_any _

/-- The coordinates of the cube of `[0, m - 1]`. -/
abbrev Ip (n : ℕ) : Type v := Int (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up (pn n))

/-- The coordinate `t_{m-1}` of the cube of `[0, m]`. -/
def cp (n : ℕ) : Co.{v} n := ⟨ULift.up (pn n), zero_lt_pn, pn_lt_last⟩

/-- **The open box** `(Q × {0}) ∪ (∂Q × Δ[1])` in the cube of `[0, m]`, after splitting off `t_{m-1}`. -/
noncomputable def topBoxL (n : ℕ) : (Qc.{v} n).Subcomplex :=
  (Subcomplex.unionProd (bd (Rest (cp.{v} n))) (Λ[1, 0] : (Δ[1] : SSet.{v}).Subcomplex)).preimage
    (splitIso (cp.{v} n)).hom

lemma mem_topBoxL {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U) :
    x ∈ (topBoxL.{v} n).obj U ↔ cv x (cp n) = cst 0 U ∨ ∃ w, w ≠ cp n ∧ ∃ ε, cv x w = cst ε U := by
  change ((splitHom (cp.{v} n)).app U x) ∈ (Subcomplex.unionProd _ _).obj U ↔ _
  refine Iff.trans (Subcomplex.mem_unionProd_iff _ _ ((splitHom (cp.{v} n)).app U x)) ?_
  rw [mem_horn10, mem_bd]
  change cv x (cp n) = cst 0 U ∨ (∃ (w : Rest (cp.{v} n)) (ε : Fin 2), cv x w.1 = cst ε U) ↔ _
  constructor
  · rintro (h0 | ⟨w, ε, hw⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨w.1, w.2, ε, hw⟩
  · rintro (h0 | ⟨w, hw, ε, hwε⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨⟨w, hw⟩, ε, hwε⟩

lemma lt_pn_of_ne_cp (w : Co.{v} n) (hw : w ≠ cp n) : w.1.down < pn n := by
  have h0 : w.1.down < Fin.last (n + 2) := w.2.2
  have hne : w.1.down ≠ pn n := fun e => hw (Subtype.ext (ULift.ext e))
  have vp := val_pn (n := n)
  simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.val_last] at h0 hne vp ⊢
  omega

lemma subG_pn : subG.{v} (Fin.last (n + 2)) 0 (pn n) = bd (Ip.{v} n) := by
  ext U x
  rw [mem_subG_iff, mem_bd]
  constructor
  · rintro ⟨c | w, hp⟩
    · exact ⟨c.1, 1, hp⟩
    · exact ⟨w.1, 0, hp⟩
  · rintro ⟨w, ε, hw⟩
    have h1 : (0 : Fin (n + 3)) < w.1.down := w.2.1
    have h2 : w.1.down < pn n := w.2.2
    rcases Fin.exists_fin_two.1 ⟨ε, rfl⟩ with rfl | rfl
    · exact ⟨.inr ⟨w, ne_of_lt (h2.trans pn_lt_last)⟩, hw⟩
    · exact ⟨.inl ⟨w, contL_of_lt h2 h1.le, contL_of_pos h1 h2.le⟩, hw⟩

lemma subG_zeroL : subG.{v} (Fin.last (n + 2)) 0 (Fin.last (n + 2)) = topBoxL.{v} n := by
  ext U x
  rw [mem_subG_iff, mem_topBoxL]
  constructor
  · rintro ⟨c | w, hp⟩
    · refine Or.inr ⟨c.1, fun e => ?_, 1, hp⟩
      have hc1 := c.2.1
      rw [e] at hc1
      exact not_contL_zero_pn hc1
    · by_cases hw : w.1 = cp n
      · exact Or.inl (hw ▸ hp)
      · exact Or.inr ⟨w.1, hw, 0, hp⟩
  · rintro (h0 | ⟨w, hw, ε, hwε⟩)
    · exact ⟨.inr ⟨cp n, pn_ne_last⟩, h0⟩
    · have h1 := lt_pn_of_ne_cp w hw
      have h0 : (0 : Fin (n + 3)) < w.1.down := w.2.1
      rcases Fin.exists_fin_two.1 ⟨ε, rfl⟩ with rfl | rfl
      · exact ⟨.inr ⟨w, ne_of_lt (h1.trans pn_lt_last)⟩, hwε⟩
      · exact ⟨.inl ⟨w, contL_of_lt h1 (Fin.zero_le _), contL_of_pos h0 (Fin.le_last _)⟩, hwε⟩

/-- **The known boundary map of `f_{0, m-1}`.** -/
noncomputable def g1L : ((bd (Ip.{v} n) : (Cube (Ip.{v} n)).Subcomplex) : SSet.{v}) ⟶
    EnrichedCategory.Hom (V := SSet.{v}) (xo h (hvL n) 0) (xo h (hvL n) (pn n)) :=
  Subcomplex.homOfLE (le_of_eq subG_pn.symm) ≫ gG h (hvL n) 0 (pn n)

/-- **The known map of `f_{0m}` on the open box.** -/
noncomputable def g0L : ((topBoxL.{v} n : (Qc.{v} n).Subcomplex) : SSet.{v}) ⟶
    EnrichedCategory.Hom (V := SSet.{v}) (xo h (hvL n) 0) (xo h (hvL n) (Fin.last (n + 2))) :=
  Subcomplex.homOfLE (le_of_eq subG_zeroL.symm) ≫ gG h (hvL n) 0 (Fin.last (n + 2))

lemma rdL_mem_bd {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U) (hx : x ∈ (topBoxL.{v} n).obj U)
    (h1 : cv x (cp n) = cst 1 U) :
    (rdL _ _ _ (show ULift.up.{v} (pn n) < ULift.up (Fin.last (n + 2)) from pn_lt_last)).app U x ∈ (bd (Ip.{v} n)).obj U := by
  rcases (mem_topBoxL x).1 hx with h0 | ⟨w, hw, ε, hwε⟩
  · exact absurd (h0.symm.trans h1) cst_ne
  · exact (mem_bd _).2 ⟨⟨w.1, w.2.1, lt_pn_of_ne_cp w hw⟩, ε, hwε⟩

/-- **The top boundary of the open box is the postcomposition of `g₁` with `f_{m-1, m}`.** -/
theorem top_compatL {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U) (hx : x ∈ (topBoxL.{v} n).obj U)
    (h1 : cv x (cp n) = cst 1 U) :
    (g0L h).app U ⟨x, hx⟩ =
      (eComp SSet.{v} (xo h (hvL n) 0) (xo h (hvL n) (pn n)) (xo h (hvL n) (Fin.last (n + 2)))).app U
        ((g1L h).app U ⟨_, rdL_mem_bd x hx h1⟩,
        (fPc h (hvL n) (pn n) (Fin.last (n + 2)) pn_lt_last.le contL_pn_last).app U
          ((rdR _ _ _ (show ULift.up.{v} (0 : Fin (n + 3)) < ULift.up (pn n) from zero_lt_pn)).app U x)) := by
  have hx' : x ∈ (subG.{v} (Fin.last (n + 2)) 0 (Fin.last (n + 2))).obj U := by rw [subG_zeroL]; exact hx
  have hy' : (rdL _ _ _ (show ULift.up.{v} (pn n) < ULift.up (Fin.last (n + 2)) from pn_lt_last)).app U x ∈
      (subG.{v} (Fin.last (n + 2)) 0 (pn n)).obj U := by rw [subG_pn]; exact rdL_mem_bd x hx h1
  change (gG h (hvL n) 0 (Fin.last (n + 2))).app U ⟨x, hx'⟩ = (eComp SSet.{v} _ _ _).app U (
    (gG h (hvL n) 0 (pn n)).app U ⟨_, hy'⟩, _)
  rcases (mem_topBoxL x).1 hx with h0 | ⟨w, hw, ε, hwε⟩
  · exact absurd (h0.symm.trans h1) cst_ne
  have hw1 := lt_pn_of_ne_cp w hw
  have hw0 : (0 : Fin (n + 3)) < w.1.down := w.2.1
  let w' : Ip.{v} n := ⟨w.1, hw0, hw1⟩
  rcases Fin.exists_fin_two.1 ⟨ε, rfl⟩ with rfl | rfl
  · -- a negative face `t_w = 0`
    have hwne : w.1.down ≠ Fin.last (n + 2) := ne_of_lt (hw1.trans pn_lt_last)
    rw [gG_app h (hvL n) (.inr ⟨w, hwne⟩) ⟨x, hx'⟩ hwε,
      gG_app h (hvL n) (.inr ⟨w', hwne⟩) ⟨_, hy'⟩ (show cv _ w' = cst 0 U from hwε)]
    have hs := glue_split _ _ _ (show ULift.up.{v} (0 : Fin (n + 3)) < ULift.up (pn n) from zero_lt_pn)
      (show ULift.up.{v} (pn n) < ULift.up (Fin.last (n + 2)) from pn_lt_last) x h1
    have hne1 : pn n ≠ w.1.down := (ne_of_lt hw1).symm
    have e := canG_glue_app h (hvL n) (SimplexCategory.δ w.1.down) (adm_δ _ hwne) (strictMono_δ _) 0 (pn n)
      (Fin.last (n + 2)) (pre _ 0 (int_ne_left w)) (pre _ (pn n) hne1) (pre _ _ (int_ne_right w)) (pre_spec _ _ _)
      (pre_spec _ _ _) (pre_spec _ _ _) (pre_le _ _ _ _ _ zero_lt_pn.le) (pre_le _ _ _ _ _ pn_lt_last.le)
      ((rdL _ _ _ (show ULift.up.{v} (pn n) < ULift.up (Fin.last (n + 2)) from pn_lt_last)).app U x)
      ((rdR _ _ _ (show ULift.up.{v} (0 : Fin (n + 3)) < ULift.up (pn n) from zero_lt_pn)).app U x)
    rw [hs] at e
    refine e.trans ?_
    rw [fPc_eq h (hvL n) (pn n) (Fin.last (n + 2)) pn_lt_last.le contL_pn_last w.1.down hwne
      (fun hh => absurd (hh.1.trans hw1) (lt_irrefl _)) _ _ (pre_spec _ _ hne1) (pre_spec _ _ (int_ne_right w))
      (pre_le _ _ _ _ _ pn_lt_last.le)]
    rfl
  · -- a positive face `t_c = 1`, `c < m - 1`
    have hc₁ : Cont (Fin.last (n + 2)) 0 w.1.down := contL_of_lt hw1 (Fin.zero_le _)
    have hc₂ : Cont (Fin.last (n + 2)) w.1.down (Fin.last (n + 2)) := contL_of_pos hw0 (Fin.le_last _)
    have hc₂' : Cont (Fin.last (n + 2)) w.1.down (pn n) := contL_of_pos hw0 hw1.le
    rw [gG_app h (hvL n) (.inl ⟨w, hc₁, hc₂⟩) ⟨x, hx'⟩ hwε,
      gG_app h (hvL n) (.inl ⟨w', hc₁, hc₂'⟩) ⟨_, hy'⟩ (show cv _ w' = cst 1 U from hwε)]
    change (Mpc h (hvL n) 0 w.1.down (Fin.last (n + 2)) hw0 w.2.2 hc₁ hc₂).app U x = (eComp SSet.{v} _ _ _).app U (
      (Mpc h (hvL n) 0 w.1.down (pn n) hw0 hw1 hc₁ hc₂').app U _, _)
    rw [Mpc_app, Mpc_app]
    have e1 := fPc_glue_app h (hvL n) w.1.down (pn n) (Fin.last (n + 2)) hw1.le pn_lt_last.le hc₂
      ((rdL _ _ _ (show ULift.up.{v} (pn n) < ULift.up (Fin.last (n + 2)) from pn_lt_last)).app U
        ((rdR _ _ _ (show ULift.up.{v} (0 : Fin (n + 3)) < ULift.up w.1.down from hw0)).app U x))
      ((rdR _ _ _ (show ULift.up.{v} w.1.down < ULift.up (pn n) from hw1)).app U
        ((rdR _ _ _ (show ULift.up.{v} (0 : Fin (n + 3)) < ULift.up w.1.down from hw0)).app U x))
    rw [glue_split _ _ _ (show ULift.up.{v} w.1.down < ULift.up (pn n) from hw1)
      (show ULift.up.{v} (pn n) < ULift.up (Fin.last (n + 2)) from pn_lt_last) _ h1] at e1
    rw [e1, comp_assoc_app]
    rfl

/-! ### Fillers -/

section Fillers

variable (σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O)
  (hσ : (horn.{max u v} (n + 2) (Fin.last (n + 2))).ι ≫ σ = h)

theorem fG_bdL : (bd (Ip.{v} n)).ι ≫ fG h (hvL n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up (pn n)⟩ zero_lt_pn.le = g1L h := by
  unfold g1L
  rw [← fG_subG h (hvL n) σ hσ 0 (pn n) zero_lt_pn.le, ← Category.assoc, Subcomplex.homOfLE_ι]

theorem fG_boxL : (topBoxL.{v} n).ι ≫ fG h (hvL n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩ (Fin.zero_le _) =
    g0L h := by
  unfold g0L
  rw [← fG_subG h (hvL n) σ hσ 0 (Fin.last (n + 2)) (Fin.zero_le _), ← Category.assoc, Subcomplex.homOfLE_ι]

theorem fG_topL : glue (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up (pn n)) (ULift.up (Fin.last (n + 2))) ≫
      fG h (hvL n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩ (Fin.zero_le _) =
    (fG h (hvL n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up (pn n)⟩ zero_lt_pn.le ⊗ₘ
      fPc h (hvL n) (pn n) (Fin.last (n + 2)) pn_lt_last.le contL_pn_last) ≫ eComp SSet.{v} _ _ _ := by
  rw [← fG_cont h (hvL n) σ hσ (pn n) (Fin.last (n + 2)) _ contL_pn_last]
  exact fG_comp h (hvL n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up (pn n)⟩ ⟨ULift.up (Fin.last (n + 2))⟩ zero_lt_pn.le pn_lt_last.le

end Fillers

variable (L₁ : Cube (Ip.{v} n) ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h (hvL n) 0) (xo h (hvL n) (pn n)))
  (L₀ : Qc.{v} n ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h (hvL n) 0) (xo h (hvL n) (Fin.last (n + 2))))
  (hL₁ : (bd (Ip.{v} n)).ι ≫ L₁ = g1L h) (hL₀ : (topBoxL.{v} n).ι ≫ L₀ = g0L h)
  (htop : glue (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up (pn n)) (ULift.up (Fin.last (n + 2))) ≫ L₀ =
    (L₁ ⊗ₘ fPc h (hvL n) (pn n) (Fin.last (n + 2)) pn_lt_last.le contL_pn_last) ≫ eComp SSet.{v} _ _ _)

include hL₁ in
lemma hL₁_appL (U : SimplexCategoryᵒᵖ) (x : (Cube (Ip.{v} n)).obj U)
    (hx : x ∈ (subG.{v} (Fin.last (n + 2)) 0 (pn n)).obj U) :
    L₁.app U x = (gG h (hvL n) 0 (pn n)).app U ⟨x, hx⟩ :=
  ConcreteCategory.congr_hom (NatTrans.congr_app hL₁ U) ⟨x, by rw [← subG_pn]; exact hx⟩

include hL₀ in
lemma hL₀_appL (U : SimplexCategoryᵒᵖ) (x : (Qc.{v} n).obj U)
    (hx : x ∈ (subG.{v} (Fin.last (n + 2)) 0 (Fin.last (n + 2))).obj U) :
    L₀.app U x = (gG h (hvL n) 0 (Fin.last (n + 2))).app U ⟨x, hx⟩ :=
  ConcreteCategory.congr_hom (NatTrans.congr_app hL₀ U) ⟨x, by rw [← subG_zeroL]; exact hx⟩

open scoped Classical in
/-- **The filler data**: the canonical interval maps, `L₁` and `L₀`. -/
noncomputable def fillDataL : CubeData (ULift.{v} (Fin (n + 3))) O where
  x t := xo h (hvL n) t.as.down
  f a b hab := if hc : Cont (Fin.last (n + 2)) a.as.down b.as.down then fPc h (hvL n) a.as.down b.as.down hab hc
    else if hb : b.as.down = pn n then
      castI a b 0 (pn n) (not_contL hab hc).1 hb ≫ L₁ ≫ eqToHom (by rw [(not_contL hab hc).1, hb])
    else castI a b 0 (Fin.last (n + 2)) (not_contL hab hc).1 ((not_contL hab hc).2.resolve_left hb) ≫ L₀ ≫
      eqToHom (by rw [(not_contL hab hc).1, (not_contL hab hc).2.resolve_left hb])
  f_id a := by
    rw [dite_eq_left (contL_self _)]
    exact fPc_id h (hvL n) _ _
  comp a c b h₁ h₂ := by
    by_cases hc : Cont (Fin.last (n + 2)) a.as.down b.as.down
    · rw [dite_eq_left hc, dite_eq_left (cont_left h₁.le h₂.le hc), dite_eq_left (cont_right h₁.le h₂.le hc)]
      exact fPc_comp h (hvL n) _ _ _ h₁.le h₂.le hc
    · obtain ⟨ha0, hbb⟩ := not_contL (h₁.le.trans h₂.le) hc
      have hc0 : (0 : Fin (n + 3)) < c.as.down := ha0 ▸ h₁
      have hcb : Cont (Fin.last (n + 2)) c.as.down b.as.down := contL_of_pos hc0 h₂.le
      rw [dite_eq_right hc, dite_eq_left hcb]
      rcases hbb with hbp | hbl
      · have hac : Cont (Fin.last (n + 2)) a.as.down c.as.down := contL_of_lt (hbp ▸ h₂) h₁.le
        rw [dite_eq_left hbp, dite_eq_left hac]
        obtain ⟨⟨a⟩⟩ := a
        obtain ⟨⟨b⟩⟩ := b
        obtain ⟨⟨c⟩⟩ := c
        change a = 0 at ha0
        change b = pn n at hbp
        subst ha0 hbp
        refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun yz => ?_)
        obtain ⟨y, z⟩ := yz
        have hq := glue_mem_face (h₁ : ULift.up.{v} (0 : Fin (n + 3)) < ULift.up c)
          (h₂ : ULift.up c < ULift.up (pn n))
          ((y, z) : (Cube (Int (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up c)) ⊗
            Cube (Int (ULift.up.{v} c) (ULift.up (pn n))) : SSet.{v}).obj U)
        have e := L_appG h (hvL n) 0 (pn n) L₁ (hL₁_appL h L₁ hL₁)
          (.inl ⟨⟨ULift.up c, h₁, h₂⟩, hac, hcb⟩) _ hq
        change L₁.app U _ = (eComp SSet.{v} _ _ _).app U ((fPc h (hvL n) 0 c h₁.le hac).app U y,
          (fPc h (hvL n) c (pn n) h₂.le hcb).app U z)
        refine e.trans ((Mpc_app h (hvL n) 0 c (pn n) h₁ h₂ _ _ _).trans ?_)
        rw [rdL_glue _ _ _ h₂, rdR_glue _ _ _ h₁]
      · have hbp : ¬ b.as.down = pn n := by rw [hbl]; exact pn_ne_last.symm
        rw [dite_eq_right hbp]
        by_cases hcp : c.as.down = pn n
        · have hac : ¬ Cont (Fin.last (n + 2)) a.as.down c.as.down := by rw [ha0, hcp]; exact not_contL_zero_pn
          rw [dite_eq_right hac, dite_eq_left hcp]
          obtain ⟨⟨a⟩⟩ := a
          obtain ⟨⟨b⟩⟩ := b
          obtain ⟨⟨c⟩⟩ := c
          change a = 0 at ha0
          change b = Fin.last (n + 2) at hbl
          change c = pn n at hcp
          subst ha0 hbl hcp
          refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun yz => ?_)
          exact ConcreteCategory.congr_hom (NatTrans.congr_app htop U) yz
        · have hcp' : c.as.down < pn n := by
            have h2 : c.as.down < Fin.last (n + 2) := hbl ▸ h₂
            have vp := val_pn (n := n)
            simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.val_last] at h2 hcp vp ⊢
            omega
          have hac : Cont (Fin.last (n + 2)) a.as.down c.as.down := contL_of_lt hcp' h₁.le
          rw [dite_eq_left hac]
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
          have e := L_appG h (hvL n) 0 (Fin.last (n + 2)) L₀ (hL₀_appL h L₀ hL₀)
            (.inl ⟨⟨ULift.up c, h₁, h₂⟩, hac, hcb⟩) _ hq
          change L₀.app U _ = (eComp SSet.{v} _ _ _).app U ((fPc h (hvL n) 0 c h₁.le hac).app U y,
            (fPc h (hvL n) c (Fin.last (n + 2)) h₂.le hcb).app U z)
          refine e.trans ((Mpc_app h (hvL n) 0 c (Fin.last (n + 2)) h₁ h₂ _ _ _).trans ?_)
          rw [rdL_glue _ _ _ h₂, rdR_glue _ _ _ h₁]

include hL₁ hL₀ in
/-- **The faces of the filler are the faces of the horn**, on cube maps. -/
lemma fill_face_cubeL (j : Fin (n + 3)) (hj : j ≠ Fin.last (n + 2)) (a₁ b₁ : Fin (n + 2)) (hab : a₁ ≤ b₁) :
    dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab ≫
      (fillDataL h L₁ L₀ hL₁ hL₀ htop).f ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩
        ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩ (mono_le (SimplexCategory.δ j).toOrderHom.uliftMap hab) =
      cf h (hvL n) (SimplexCategory.δ j) (adm_δ j hj) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab := by
  classical
  have hmab := (Fin.strictMono_succAbove j).monotone hab
  by_cases hc : Cont (Fin.last (n + 2)) (j.succAbove a₁) (j.succAbove b₁)
  · have hc' : Cont (Fin.last (n + 2)) ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)).down
        ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)).down := hc
    dsimp only [fillDataL]
    rw [dite_eq_left hc']
    exact face_dir h (hvL n) j (jc hc) hj (jc_ne_k hc) a₁ b₁ hab (jc_not_inside hc) _ _
      (pre_spec _ _ (ne_jc_left hc)) (pre_spec _ _ (ne_jc_right hc)) (pre_le _ _ _ _ _ hmab)
  · obtain ⟨ha0, hbb⟩ := not_contL hmab hc
    have hc' : ¬ Cont (Fin.last (n + 2)) ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)).down
        ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)).down := hc
    have hja := Fin.succAbove_ne j a₁
    have hjb := Fin.succAbove_ne j b₁
    have hj0 : 0 < j := by
      rw [ha0] at hja
      exact lt_of_le_of_ne (Fin.zero_le _) hja
    dsimp only [fillDataL]
    rw [dite_eq_right hc']
    by_cases hbp : j.succAbove b₁ = pn n
    · have hbp' : ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)).down = pn n := hbp
      rw [dite_eq_left hbp']
      have hin : (0 : Fin (n + 3)) < j ∧ j < pn n := by
        refine ⟨hj0, ?_⟩
        rw [hbp] at hjb
        have vp := val_pn (n := n)
        have hjl := Fin.le_last j
        simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_last] at hj hjb vp hjl ⊢
        omega
      have claim := special_face h (hvL n) 0 (pn n) L₁ (hL₁_appL h L₁ hL₁) j hj a₁ b₁ hab ha0 hbp hin
      rw [← Category.assoc, ← Category.assoc, Category.assoc (dir _ _ _ _), claim, Category.assoc, eqToHom_trans]
      exact Category.comp_id _
    · have hbp' : ¬ ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)).down = pn n := hbp
      rw [dite_eq_right hbp']
      have hbl := hbb.resolve_left hbp
      have hin : (0 : Fin (n + 3)) < j ∧ j < Fin.last (n + 2) :=
        ⟨hj0, lt_of_le_of_ne (Fin.le_last _) hj⟩
      have claim := special_face h (hvL n) 0 (Fin.last (n + 2)) L₀ (hL₀_appL h L₀ hL₀) j hj a₁ b₁ hab ha0 hbl hin
      rw [← Category.assoc, ← Category.assoc, Category.assoc (dir _ _ _ _), claim, Category.assoc, eqToHom_trans]
      exact Category.comp_id _

/-- **The filler** of the horn missing `m`. -/
noncomputable def fillerL : EnrichedFunctor SSet.{v} (T.{v} (n + 2)) O := ofData _ _ (fillDataL h L₁ L₀ hL₁ hL₀ htop)

theorem fillerL_face (j : Fin (n + 3)) (hj : j ≠ Fin.last (n + 2)) :
    (hcNerve O).map (SimplexCategory.δ j).op (fillerL h L₁ L₀ hL₁ hL₀ htop) = Fφ h (SimplexCategory.δ j) (adm_δ j hj) := by
  refine eq_of_tmap (fun t => xo h (hvL n) ((SimplexCategory.δ j).toOrderHom t.as.down)) (fun t => rfl)
    (Fφ_obj h (hvL n) _ _) fun a' b' => ?_
  by_cases hab : a'.as ≤ b'.as
  · rw [← cancel_epi (cubeIso hab).inv]
    obtain ⟨⟨a₁⟩⟩ := a'
    obtain ⟨⟨b₁⟩⟩ := b'
    have e1 := toData_comp (SimplexCategory.δ j).toOrderHom.uliftMap (fillerL h L₁ L₀ hL₁ hL₀ htop) ⟨ULift.up a₁⟩
      ⟨ULift.up b₁⟩ hab
    have e2 := toData_ofData_f (fillDataL h L₁ L₀ hL₁ hL₀ htop)
      ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩
      ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩ (mono_le _ hab)
    have e3 := fill_face_cubeL h L₁ L₀ hL₁ hL₀ htop j hj a₁ b₁ hab
    have L1 : (cubeIso hab).inv ≫ tmap
        ((SimplicialThickening.functor (SimplexCategory.δ j).toOrderHom.uliftMap).comp SSet.{v}
          (fillerL h L₁ L₀ hL₁ hL₀ htop))
        (fun t => xo h (hvL n) ((SimplexCategory.δ j).toOrderHom t.as.down)) (fun t => rfl) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ =
        (toData _ O ((SimplicialThickening.functor (SimplexCategory.δ j).toOrderHom.uliftMap).comp SSet.{v}
          (fillerL h L₁ L₀ hL₁ hL₀ htop))).f ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab := by
      unfold tmap
      rw [← Category.assoc]
      exact Category.comp_id _
    exact L1.trans (e1.trans ((congrArg (fun x => dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up a₁⟩
      ⟨ULift.up b₁⟩ hab ≫ x) e2).trans e3))
  · exact hom_ext_of_empty (nerve_path_empty hab) _ _

/-- **The filler fills the horn missing `m`.** -/
theorem fillerL_spec : (horn.{max u v} (n + 2) (Fin.last (n + 2))).ι ≫
    SSet.yonedaEquiv.symm (show (hcNerve.{v, u} O) _⦋n + 2⦌ from fillerL h L₁ L₀ hL₁ hL₀ htop) = h := by
  apply horn.hom_ext
  intro j hj
  rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← Category.assoc, horn.ι_ι,
    show stdSimplex.δ j = stdSimplex.map (SimplexCategory.δ j) from rfl, ← SSet.yonedaEquiv_naturality,
    Equiv.apply_symm_apply, fillerL_face h L₁ L₀ hL₁ hL₀ htop j hj, horn_ι_eq_hσ.{max u v} j hj]
  rfl

lemma fG_fillerL_eq (a b : T.{v} (n + 2)) (hab : a.as ≤ b.as) :
    fG h (hvL n) (SSet.yonedaEquiv.symm (show (hcNerve.{v, u} O) _⦋n + 2⦌ from fillerL h L₁ L₀ hL₁ hL₀ htop))
      (fillerL_spec h L₁ L₀ hL₁ hL₀ htop) a b hab = (fillDataL h L₁ L₀ hL₁ hL₀ htop).f a b hab := by
  have e1 := tmap_eq_of_eq (G := Fs (SSet.yonedaEquiv.symm (show (hcNerve.{v, u} O) _⦋n + 2⦌ from
      fillerL h L₁ L₀ hL₁ hL₀ htop))) (G' := fillerL h L₁ L₀ hL₁ hL₀ htop) (Equiv.apply_symm_apply _ _)
    (fun t => xo h (hvL n) t.as.down) (filler_obj' h (hvL n) _ (fillerL_spec h L₁ L₀ hL₁ hL₀ htop)) (fun t => rfl) a b
  unfold fG
  rw [e1]
  exact toData_ofData_f (fillDataL h L₁ L₀ hL₁ hL₀ htop) a b hab

/-- The `f_{0, m-1}` of the filler is `L₁`. -/
theorem fG_fillerL_pn :
    fG h (hvL n) (SSet.yonedaEquiv.symm (show (hcNerve.{v, u} O) _⦋n + 2⦌ from fillerL h L₁ L₀ hL₁ hL₀ htop))
      (fillerL_spec h L₁ L₀ hL₁ hL₀ htop) ⟨ULift.up 0⟩ ⟨ULift.up (pn n)⟩ zero_lt_pn.le = L₁ := by
  classical
  rw [fG_fillerL_eq]
  have hc : ¬ Cont (Fin.last (n + 2)) (⟨ULift.up.{v} (0 : Fin (n + 3))⟩ : T.{v} (n + 2)).as.down
      (⟨ULift.up.{v} (pn n)⟩ : T.{v} (n + 2)).as.down := not_contL_zero_pn
  have hb : (⟨ULift.up.{v} (pn n)⟩ : T.{v} (n + 2)).as.down = pn n := rfl
  dsimp only [fillDataL]
  rw [dite_eq_right hc, dite_eq_left hb]
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  rfl

/-- The `f_{0m}` of the filler is `L₀`. -/
theorem fG_fillerL_zero :
    fG h (hvL n) (SSet.yonedaEquiv.symm (show (hcNerve.{v, u} O) _⦋n + 2⦌ from fillerL h L₁ L₀ hL₁ hL₀ htop))
      (fillerL_spec h L₁ L₀ hL₁ hL₀ htop) ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩ (Fin.zero_le _) = L₀ := by
  classical
  rw [fG_fillerL_eq]
  have hc : ¬ Cont (Fin.last (n + 2)) (⟨ULift.up.{v} (0 : Fin (n + 3))⟩ : T.{v} (n + 2)).as.down
      (⟨ULift.up.{v} (Fin.last (n + 2))⟩ : T.{v} (n + 2)).as.down := not_contL_zero_last
  have hb : ¬ (⟨ULift.up.{v} (Fin.last (n + 2))⟩ : T.{v} (n + 2)).as.down = pn n := pn_ne_last.symm
  dsimp only [fillDataL]
  rw [dite_eq_right hc, dite_eq_right hb]
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  rfl

end Last

section DescriptionL

variable {n : ℕ} (h : (horn.{max u v} (n + 2) (Fin.last (n + 2)) : SSet.{max u v}) ⟶ hcNerve.{v, u} O)

/-- **The cubical description of the horn missing `m`** (`m = n + 2 ≥ 2`): the mirror image of
`outer_horn_zero_description`, with `[0, m - 1]` in place of `[1, m]`, `t_{m-1}` in place of `t_1`, and
postcomposition with `f_{m-1, m}` in place of precomposition with `f_{01}`. -/
theorem outer_horn_last_description :
    (∀ a b : Fin (n + 3), a ≤ b → (Cont (Fin.last (n + 2)) a b ↔ ¬ (a = 0 ∧ (b = pn n ∨ b = Fin.last (n + 2))))) ∧
    (∀ (σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O) (hσ : (horn.{max u v} (n + 2) (Fin.last (n + 2))).ι ≫ σ = h)
        (a b : Fin (n + 3)) (hab : a ≤ b) (hc : Cont (Fin.last (n + 2)) a b),
        fG h (hvL n) σ hσ ⟨ULift.up a⟩ ⟨ULift.up b⟩ hab = fPc h (hvL n) a b hab hc) ∧
    (∀ (σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O) (hσ : (horn.{max u v} (n + 2) (Fin.last (n + 2))).ι ≫ σ = h),
        (bd (Ip.{v} n)).ι ≫ fG h (hvL n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up (pn n)⟩ zero_lt_pn.le = g1L h) ∧
    (∀ (σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O) (hσ : (horn.{max u v} (n + 2) (Fin.last (n + 2))).ι ≫ σ = h),
        (topBoxL.{v} n).ι ≫ fG h (hvL n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩ (Fin.zero_le _) = g0L h) ∧
    (∀ (σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O) (hσ : (horn.{max u v} (n + 2) (Fin.last (n + 2))).ι ≫ σ = h),
        glue (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up (pn n)) (ULift.up (Fin.last (n + 2))) ≫
          fG h (hvL n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩ (Fin.zero_le _) =
        (fG h (hvL n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up (pn n)⟩ zero_lt_pn.le ⊗ₘ
          fPc h (hvL n) (pn n) (Fin.last (n + 2)) pn_lt_last.le contL_pn_last) ≫ eComp SSet.{v} _ _ _) ∧
    (∀ {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U) (hx : x ∈ (topBoxL.{v} n).obj U) (h1 : cv x (cp n) = cst 1 U),
      (g0L h).app U ⟨x, hx⟩ =
        (eComp SSet.{v} (xo h (hvL n) 0) (xo h (hvL n) (pn n)) (xo h (hvL n) (Fin.last (n + 2)))).app U
          ((g1L h).app U ⟨_, rdL_mem_bd x hx h1⟩,
          (fPc h (hvL n) (pn n) (Fin.last (n + 2)) pn_lt_last.le contL_pn_last).app U
            ((rdR _ _ _ (show ULift.up.{v} (0 : Fin (n + 3)) < ULift.up (pn n) from zero_lt_pn)).app U x))) ∧
    ∀ (L₁ : Cube (Ip.{v} n) ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h (hvL n) 0) (xo h (hvL n) (pn n)))
      (L₀ : Qc.{v} n ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h (hvL n) 0) (xo h (hvL n) (Fin.last (n + 2)))),
      (bd (Ip.{v} n)).ι ≫ L₁ = g1L h → (topBoxL.{v} n).ι ≫ L₀ = g0L h →
      glue (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up (pn n)) (ULift.up (Fin.last (n + 2))) ≫ L₀ =
        (L₁ ⊗ₘ fPc h (hvL n) (pn n) (Fin.last (n + 2)) pn_lt_last.le contL_pn_last) ≫ eComp SSet.{v} _ _ _ →
      ∃ (σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O) (hσ : (horn.{max u v} (n + 2) (Fin.last (n + 2))).ι ≫ σ = h),
        fG h (hvL n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up (pn n)⟩ zero_lt_pn.le = L₁ ∧
        fG h (hvL n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩ (Fin.zero_le _) = L₀ :=
  ⟨fun _ _ hab => contL_iff hab, fun σ hσ a b hab hc => fG_cont h (hvL n) σ hσ a b hab hc,
    fun σ hσ => fG_bdL h σ hσ, fun σ hσ => fG_boxL h σ hσ, fun σ hσ => fG_topL h σ hσ,
    fun x hx h1 => top_compatL h x hx h1,
    fun L₁ L₀ hL₁ hL₀ htop => ⟨_, fillerL_spec h L₁ L₀ hL₁ hL₀ htop, fG_fillerL_pn h L₁ L₀ hL₁ hL₀ htop,
      fG_fillerL_zero h L₁ L₀ hL₁ hL₀ htop⟩⟩

end DescriptionL

end CoherentHorn

end StableAdams.SectionedFibrationClassification
