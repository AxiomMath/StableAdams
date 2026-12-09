module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.IntervalBoundaryMap
public import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.CubicalHorn
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.FaceThroughInterval

@[expose] public section

/-!
# Outer horns in the coherent nerve: the horn missing `0`

For a horn `Λ^0[m] → N_hc C` (`m ≥ 2`), the only intervals not contained in an included face are
`[1, m]` and `[0, m]`. The known data are a map `g₁` on the boundary of the cube of `[1, m]` and a map
`g₀` on the open box `(Q × {0}) ∪ (∂Q × Δ[1])` of the cube of `[0, m]` (splitting off `t_1`), whose
top boundary is the precomposition of `g₁` with `f_{01}`. Every filler has these restrictions, and
conversely every pair of extensions compatible on the top face is the pair of maps of a filler.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentHorn

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

section Arith

variable {n : ℕ}

lemma val_one' : ((1 : Fin (n + 3)) : ℕ) = 1 := rfl

lemma zero_lt_one' : (0 : Fin (n + 3)) < 1 := by rw [Fin.lt_def]; simp

lemma one_lt_last' : (1 : Fin (n + 3)) < Fin.last (n + 2) := by rw [Fin.lt_def]; simp

lemma cont0_of_lt_last {a b : Fin (n + 3)} (hb : b < Fin.last (n + 2)) (hab : a ≤ b) : Cont (0 : Fin (n + 3)) a b := by
  refine ⟨Fin.last (n + 2), ?_, ?_, ?_, ?_⟩ <;>
    simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_last, Fin.val_zero, not_and, not_lt] at hb hab ⊢ <;>
    omega

lemma cont0_of_one_lt {a b : Fin (n + 3)} (ha : 1 < a) (hab : a ≤ b) : Cont (0 : Fin (n + 3)) a b := by
  have v1 := val_one' (n := n)
  refine ⟨1, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_zero, not_and, not_lt] at ha hab v1 ⊢ <;>
    omega

lemma cont0_self (a : Fin (n + 3)) : Cont (0 : Fin (n + 3)) a a := by
  by_cases ha : a < Fin.last (n + 2)
  · exact cont0_of_lt_last ha le_rfl
  · have : a = Fin.last (n + 2) := le_antisymm (Fin.le_last _) (not_lt.1 ha)
    subst this
    exact cont0_of_one_lt one_lt_last' le_rfl

lemma not_cont0 {a b : Fin (n + 3)} (hab : a ≤ b) (hc : ¬ Cont (0 : Fin (n + 3)) a b) :
    (a = 0 ∨ a = 1) ∧ b = Fin.last (n + 2) := by
  have hb : b = Fin.last (n + 2) := by
    by_contra hb
    exact hc (cont0_of_lt_last (lt_of_le_of_ne (Fin.le_last _) hb) hab)
  refine ⟨?_, hb⟩
  by_contra ha
  push Not at ha
  have v1 := val_one' (n := n)
  refine hc (cont0_of_one_lt ?_ hab)
  simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.val_zero] at ha v1 ⊢
  omega

/-- **The intervals not contained in an included face of `Λ^0[m]` are `[0, m]` and `[1, m]`.** -/
lemma cont0_iff {a b : Fin (n + 3)} (hab : a ≤ b) :
    Cont (0 : Fin (n + 3)) a b ↔ ¬ ((a = 0 ∨ a = 1) ∧ b = Fin.last (n + 2)) := by
  constructor
  · rintro ⟨j, hj0, hin, ha, hb⟩ ⟨ha01, rfl⟩
    have v1 := val_one' (n := n)
    rcases ha01 with rfl | rfl <;>
      simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.val_last, Fin.val_zero, not_and, not_lt] at hj0 hin ha hb v1 <;>
      omega
  · intro hn
    by_contra hc
    exact hn (not_cont0 hab hc)

lemma not_cont0_one_last : ¬ Cont (0 : Fin (n + 3)) 1 (Fin.last (n + 2)) :=
  fun hc => (cont0_iff one_lt_last'.le).1 hc ⟨Or.inr rfl, rfl⟩

lemma not_cont0_zero_last : ¬ Cont (0 : Fin (n + 3)) 0 (Fin.last (n + 2)) :=
  fun hc => (cont0_iff (Fin.zero_le _)).1 hc ⟨Or.inl rfl, rfl⟩

lemma cont0_zero_one : Cont (0 : Fin (n + 3)) 0 1 := cont0_of_lt_last one_lt_last' zero_lt_one'.le

lemma zero_ne_one' : (0 : Fin (n + 3)) ≠ 1 := ne_of_lt zero_lt_one'

end Arith

lemma cst_ne {U : SimplexCategoryᵒᵖ} : cst.{v} 0 U ≠ cst 1 U := fun hc => by
  have := congrArg (fun z => (stdSimplex.objEquiv z).toOrderHom 0) hc
  exact absurd (show (0 : Fin 2) = 1 from this) (by decide)

section Zero

variable {n : ℕ} (h : (horn.{max u v} (n + 2) (0 : Fin (n + 3)) : SSet.{max u v}) ⟶ hcNerve.{v, u} O)

/-- The vertices of the horn missing `0` lie in included faces. -/
lemma hv0 (n : ℕ) : ∀ a : Fin (n + 3), Adm (0 : Fin (n + 3)) (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a) :=
  adm_const_any 0

/-- The coordinates of the cube of `[1, m]`. -/
abbrev I1 (n : ℕ) : Type v := Int (ULift.up.{v} (1 : Fin (n + 3))) (ULift.up (Fin.last (n + 2)))

/-- The coordinate `t_1` of the cube of `[0, m]`. -/
def c1 (n : ℕ) : Co.{v} n := ⟨ULift.up 1, zero_lt_one', one_lt_last'⟩

/-- **The open box** `(Q × {0}) ∪ (∂Q × Δ[1])` in the cube of `[0, m]`, after splitting off `t_1`. -/
noncomputable def topBox (n : ℕ) : (Qc.{v} n).Subcomplex :=
  (Subcomplex.unionProd (bd (Rest (c1.{v} n))) (Λ[1, 0] : (Δ[1] : SSet.{v}).Subcomplex)).preimage
    (splitIso (c1.{v} n)).hom

lemma mem_topBox {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U) :
    x ∈ (topBox.{v} n).obj U ↔ cv x (c1 n) = cst 0 U ∨ ∃ w, w ≠ c1 n ∧ ∃ ε, cv x w = cst ε U := by
  change ((splitHom (c1.{v} n)).app U x) ∈ (Subcomplex.unionProd _ _).obj U ↔ _
  refine Iff.trans (Subcomplex.mem_unionProd_iff _ _ ((splitHom (c1.{v} n)).app U x)) ?_
  rw [mem_horn10, mem_bd]
  change cv x (c1 n) = cst 0 U ∨ (∃ (w : Rest (c1.{v} n)) (ε : Fin 2), cv x w.1 = cst ε U) ↔ _
  constructor
  · rintro (h0 | ⟨w, ε, hw⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨w.1, w.2, ε, hw⟩
  · rintro (h0 | ⟨w, hw, ε, hwε⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨⟨w, hw⟩, ε, hwε⟩

lemma one_lt_of_ne_c1 (w : Co.{v} n) (hw : w ≠ c1 n) : (1 : Fin (n + 3)) < w.1.down := by
  have h0 : (0 : Fin (n + 3)) < w.1.down := w.2.1
  have hne : w.1.down ≠ 1 := fun e => hw (Subtype.ext (ULift.ext e))
  have v1 := val_one' (n := n)
  simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.val_zero] at h0 hne v1 ⊢
  omega

lemma subG_one : subG.{v} (0 : Fin (n + 3)) 1 (Fin.last (n + 2)) = bd (I1.{v} n) := by
  ext U x
  rw [mem_subG_iff, mem_bd]
  constructor
  · rintro ⟨c | w, hp⟩
    · exact ⟨c.1, 1, hp⟩
    · exact ⟨w.1, 0, hp⟩
  · rintro ⟨w, ε, hw⟩
    have h1 : (1 : Fin (n + 3)) < w.1.down := w.2.1
    have h2 : w.1.down < Fin.last (n + 2) := w.2.2
    rcases Fin.exists_fin_two.1 ⟨ε, rfl⟩ with rfl | rfl
    · exact ⟨.inr ⟨w, (ne_of_lt (zero_lt_one'.trans h1)).symm⟩, hw⟩
    · exact ⟨.inl ⟨w, cont0_of_lt_last h2 h1.le, cont0_of_one_lt h1 h2.le⟩, hw⟩

lemma subG_zero : subG.{v} (0 : Fin (n + 3)) 0 (Fin.last (n + 2)) = topBox.{v} n := by
  ext U x
  rw [mem_subG_iff, mem_topBox]
  constructor
  · rintro ⟨c | w, hp⟩
    · refine Or.inr ⟨c.1, fun e => ?_, 1, hp⟩
      have hc2 := c.2.2
      rw [e] at hc2
      exact not_cont0_one_last hc2
    · by_cases hw : w.1 = c1 n
      · exact Or.inl (hw ▸ hp)
      · exact Or.inr ⟨w.1, hw, 0, hp⟩
  · rintro (h0 | ⟨w, hw, ε, hwε⟩)
    · exact ⟨.inr ⟨c1 n, (ne_of_lt zero_lt_one').symm⟩, h0⟩
    · have h1 := one_lt_of_ne_c1 w hw
      have h2 : w.1.down < Fin.last (n + 2) := w.2.2
      rcases Fin.exists_fin_two.1 ⟨ε, rfl⟩ with rfl | rfl
      · exact ⟨.inr ⟨w, (ne_of_lt (zero_lt_one'.trans h1)).symm⟩, hwε⟩
      · exact ⟨.inl ⟨w, cont0_of_lt_last h2 (Fin.zero_le _), cont0_of_one_lt h1 h2.le⟩, hwε⟩

/-- **The known boundary map of `f_{1m}`.** -/
noncomputable def g1 : ((bd (I1.{v} n) : (Cube (I1.{v} n)).Subcomplex) : SSet.{v}) ⟶
    EnrichedCategory.Hom (V := SSet.{v}) (xo h (hv0 n) 1) (xo h (hv0 n) (Fin.last (n + 2))) :=
  Subcomplex.homOfLE (le_of_eq subG_one.symm) ≫ gG h (hv0 n) 1 (Fin.last (n + 2))

/-- **The known map of `f_{0m}` on the open box.** -/
noncomputable def g0 : ((topBox.{v} n : (Qc.{v} n).Subcomplex) : SSet.{v}) ⟶
    EnrichedCategory.Hom (V := SSet.{v}) (xo h (hv0 n) 0) (xo h (hv0 n) (Fin.last (n + 2))) :=
  Subcomplex.homOfLE (le_of_eq subG_zero.symm) ≫ gG h (hv0 n) 0 (Fin.last (n + 2))

lemma rdR_mem_bd {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U) (hx : x ∈ (topBox.{v} n).obj U)
    (h1 : cv x (c1 n) = cst 1 U) :
    (rdR _ _ _ (show ULift.up.{v} (0 : Fin (n + 3)) < ULift.up 1 from zero_lt_one')).app U x ∈ (bd (I1.{v} n)).obj U := by
  rcases (mem_topBox x).1 hx with h0 | ⟨w, hw, ε, hwε⟩
  · exact absurd (h0.symm.trans h1) cst_ne
  · exact (mem_bd _).2 ⟨⟨w.1, one_lt_of_ne_c1 w hw, w.2.2⟩, ε, hwε⟩

/-- **The top boundary of the open box is the precomposition of `g₁` with `f_{01}`.** -/
theorem top_compat0 {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U) (hx : x ∈ (topBox.{v} n).obj U)
    (h1 : cv x (c1 n) = cst 1 U) :
    (g0 h).app U ⟨x, hx⟩ =
      (eComp SSet.{v} (xo h (hv0 n) 0) (xo h (hv0 n) 1) (xo h (hv0 n) (Fin.last (n + 2)))).app U
        ((fPc h (hv0 n) 0 1 zero_lt_one'.le cont0_zero_one).app U
          ((rdL _ _ _ (show ULift.up.{v} (1 : Fin (n + 3)) < ULift.up (Fin.last (n + 2)) from one_lt_last')).app U x),
        (g1 h).app U ⟨_, rdR_mem_bd x hx h1⟩) := by
  have hx' : x ∈ (subG.{v} (0 : Fin (n + 3)) 0 (Fin.last (n + 2))).obj U := by rw [subG_zero]; exact hx
  have hy' : (rdR _ _ _ (show ULift.up.{v} (0 : Fin (n + 3)) < ULift.up 1 from zero_lt_one')).app U x ∈
      (subG.{v} (0 : Fin (n + 3)) 1 (Fin.last (n + 2))).obj U := by rw [subG_one]; exact rdR_mem_bd x hx h1
  change (gG h (hv0 n) 0 (Fin.last (n + 2))).app U ⟨x, hx'⟩ = (eComp SSet.{v} _ _ _).app U (_,
    (gG h (hv0 n) 1 (Fin.last (n + 2))).app U ⟨_, hy'⟩)
  rcases (mem_topBox x).1 hx with h0 | ⟨w, hw, ε, hwε⟩
  · exact absurd (h0.symm.trans h1) cst_ne
  have hw1 := one_lt_of_ne_c1 w hw
  have hw2 : w.1.down < Fin.last (n + 2) := w.2.2
  let w' : I1.{v} n := ⟨w.1, hw1, hw2⟩
  rcases Fin.exists_fin_two.1 ⟨ε, rfl⟩ with rfl | rfl
  · -- a negative face `t_w = 0`
    have hwne : w.1.down ≠ 0 := (ne_of_lt (zero_lt_one'.trans hw1)).symm
    rw [gG_app h (hv0 n) (.inr ⟨w, hwne⟩) ⟨x, hx'⟩ hwε,
      gG_app h (hv0 n) (.inr ⟨w', hwne⟩) ⟨_, hy'⟩ (show cv _ w' = cst 0 U from hwε)]
    have hs := glue_split _ _ _ (show ULift.up.{v} (0 : Fin (n + 3)) < ULift.up 1 from zero_lt_one')
      (show ULift.up.{v} (1 : Fin (n + 3)) < ULift.up (Fin.last (n + 2)) from one_lt_last') x h1
    have hne1 : (1 : Fin (n + 3)) ≠ w.1.down := ne_of_lt hw1
    have e := canG_glue_app h (hv0 n) (SimplexCategory.δ w.1.down) (adm_δ _ hwne) (strictMono_δ _) 0 1 (Fin.last (n + 2))
      (pre _ 0 (int_ne_left w)) (pre _ 1 hne1) (pre _ _ (int_ne_right w)) (pre_spec _ _ _) (pre_spec _ _ _)
      (pre_spec _ _ _) (pre_le _ _ _ _ _ zero_lt_one'.le) (pre_le _ _ _ _ _ one_lt_last'.le)
      ((rdL _ _ _ (show ULift.up.{v} (1 : Fin (n + 3)) < ULift.up (Fin.last (n + 2)) from one_lt_last')).app U x)
      ((rdR _ _ _ (show ULift.up.{v} (0 : Fin (n + 3)) < ULift.up 1 from zero_lt_one')).app U x)
    rw [hs] at e
    refine e.trans ?_
    rw [fPc_eq h (hv0 n) 0 1 zero_lt_one'.le cont0_zero_one w.1.down hwne
      (fun hh => absurd (hh.2.trans hw1) (lt_irrefl _)) _ _ (pre_spec _ _ (int_ne_left w)) (pre_spec _ _ hne1)
      (pre_le _ _ _ _ _ zero_lt_one'.le)]
    rfl
  · -- a positive face `t_c = 1`, `c > 1`
    have hc₁ : Cont (0 : Fin (n + 3)) 0 w.1.down := cont0_of_lt_last hw2 (Fin.zero_le _)
    have hc₂ : Cont (0 : Fin (n + 3)) w.1.down (Fin.last (n + 2)) := cont0_of_one_lt hw1 hw2.le
    have hc₁' : Cont (0 : Fin (n + 3)) 1 w.1.down := cont0_of_lt_last hw2 hw1.le
    rw [gG_app h (hv0 n) (.inl ⟨w, hc₁, hc₂⟩) ⟨x, hx'⟩ hwε,
      gG_app h (hv0 n) (.inl ⟨w', hc₁', hc₂⟩) ⟨_, hy'⟩ (show cv _ w' = cst 1 U from hwε)]
    change (Mpc h (hv0 n) 0 w.1.down (Fin.last (n + 2)) w.2.1 hw2 hc₁ hc₂).app U x = (eComp SSet.{v} _ _ _).app U (_,
      (Mpc h (hv0 n) 1 w.1.down (Fin.last (n + 2)) hw1 hw2 hc₁' hc₂).app U _)
    rw [Mpc_app, Mpc_app]
    have e2 := fPc_glue_app h (hv0 n) 0 1 w.1.down zero_lt_one'.le hw1.le hc₁
      ((rdL _ _ _ (show ULift.up.{v} (1 : Fin (n + 3)) < ULift.up w.1.down from hw1)).app U
        ((rdL _ _ _ (show ULift.up.{v} w.1.down < ULift.up (Fin.last (n + 2)) from hw2)).app U x))
      ((rdR _ _ _ (show ULift.up.{v} (0 : Fin (n + 3)) < ULift.up 1 from zero_lt_one')).app U
        ((rdL _ _ _ (show ULift.up.{v} w.1.down < ULift.up (Fin.last (n + 2)) from hw2)).app U x))
    rw [glue_split _ _ _ (show ULift.up.{v} (0 : Fin (n + 3)) < ULift.up 1 from zero_lt_one')
      (show ULift.up.{v} (1 : Fin (n + 3)) < ULift.up w.1.down from hw1) _ h1] at e2
    rw [e2, comp_assoc_app]
    rfl

/-! ### Fillers -/

variable (σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O) (hσ : (horn.{max u v} (n + 2) (0 : Fin (n + 3))).ι ≫ σ = h)

theorem fG_bd1 : (bd (I1.{v} n)).ι ≫ fG h (hv0 n) σ hσ ⟨ULift.up 1⟩ ⟨ULift.up (Fin.last (n + 2))⟩ one_lt_last'.le =
    g1 h := by
  unfold g1
  rw [← fG_subG h (hv0 n) σ hσ 1 (Fin.last (n + 2)) one_lt_last'.le, ← Category.assoc, Subcomplex.homOfLE_ι]

theorem fG_box0 : (topBox.{v} n).ι ≫ fG h (hv0 n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩ (Fin.zero_le _) =
    g0 h := by
  unfold g0
  rw [← fG_subG h (hv0 n) σ hσ 0 (Fin.last (n + 2)) (Fin.zero_le _), ← Category.assoc, Subcomplex.homOfLE_ι]

theorem fG_top0 : glue (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up 1) (ULift.up (Fin.last (n + 2))) ≫
      fG h (hv0 n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩ (Fin.zero_le _) =
    (fPc h (hv0 n) 0 1 zero_lt_one'.le cont0_zero_one ⊗ₘ
      fG h (hv0 n) σ hσ ⟨ULift.up 1⟩ ⟨ULift.up (Fin.last (n + 2))⟩ one_lt_last'.le) ≫ eComp SSet.{v} _ _ _ := by
  rw [← fG_cont h (hv0 n) σ hσ 0 1 _ cont0_zero_one]
  exact fG_comp h (hv0 n) σ hσ ⟨ULift.up 0⟩ ⟨ULift.up 1⟩ ⟨ULift.up (Fin.last (n + 2))⟩ zero_lt_one'.le one_lt_last'.le

end Zero


end CoherentHorn

end StableAdams.SectionedFibrationClassification
