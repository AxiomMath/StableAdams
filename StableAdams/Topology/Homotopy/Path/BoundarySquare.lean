module

public import StableAdams.Topology.Homotopy.Path.PathFamily
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Parameterized path boundary squares
-/

open unitInterval Filter Topology Set

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PathModels

variable {P : Type*} {Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]

/-- Clamp a real number into the unit interval. -/
def projI (x : ℝ) : I := Set.projIcc 0 1 zero_le_one x

@[fun_prop]
theorem continuous_projI : Continuous projI := continuous_projIcc (h := zero_le_one)

theorem projI_eq {x : ℝ} {t : I} (h : x = t) : projI x = t := by
  subst h; exact Set.projIcc_val zero_le_one t

theorem coe_projI {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (projI x : ℝ) = x := by
  simp [projI, Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩]

namespace PathFamily

variable {y₀ y₁ y₂ : P → Z}

/-- Half-interval concatenation of path families. -/
def trans (α : PathFamily P Z y₀ y₁) (β : PathFamily P Z y₁ y₂) : PathFamily P Z y₀ y₂ where
  ev := ⟨fun x => if (x.2 : ℝ) ≤ 1 / 2 then α.ev (x.1, projI (2 * x.2))
      else β.ev (x.1, projI (2 * x.2 - 1)), by
    apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
    intro x hx
    rw [hx, projI_eq (t := 1) (by norm_num), projI_eq (t := 0) (by norm_num), α.target,
      β.source]⟩
  source z := by
    simp only [ContinuousMap.coe_mk, Icc.coe_zero]
    rw [ite_eq_left (by norm_num), projI_eq (t := 0) (by norm_num), α.source]
  target z := by
    simp only [ContinuousMap.coe_mk, Icc.coe_one]
    rw [ite_eq_right (by norm_num), projI_eq (t := 1) (by norm_num), β.target]

theorem trans_ev_of_le (α : PathFamily P Z y₀ y₁) (β : PathFamily P Z y₁ y₂) (z : P) {u : I}
    (h : (u : ℝ) ≤ 1 / 2) : (α.trans β).ev (z, u) = α.ev (z, projI (2 * u)) := by
  simp only [trans, ContinuousMap.coe_mk]
  rw [ite_eq_left h]

theorem trans_ev_of_ge (α : PathFamily P Z y₀ y₁) (β : PathFamily P Z y₁ y₂) (z : P) {u : I}
    (h : 1 / 2 ≤ (u : ℝ)) : (α.trans β).ev (z, u) = β.ev (z, projI (2 * u - 1)) := by
  rcases h.lt_or_eq with h | h
  · simp only [trans, ContinuousMap.coe_mk]
    rw [ite_eq_right (not_le.2 h)]
  · have h' : (u : ℝ) ≤ 1 / 2 := h.ge
    simp only [trans, ContinuousMap.coe_mk, ite_eq_left h']
    rw [← h, projI_eq (t := 1) (by norm_num), projI_eq (t := 0) (by norm_num), α.target,
      β.source]

end PathFamily

/-- Tube-lemma continuity: if `F (z₀, u₀, ·)` is constant, then `F (g x, h x)` is continuous at
`x₀` whenever `g` is, with `g x₀ = (z₀, u₀)`, for an arbitrary (possibly discontinuous) `h`. -/
theorem continuousAt_of_const_fiber {X : Type*} [TopologicalSpace X] (F : C(P × I × I, Z))
    {z₀ : P} {u₀ : I} (hF : ∀ y y', F (z₀, u₀, y) = F (z₀, u₀, y')) (g : X → P × I) (h : X → I)
    {x₀ : X} (hg : ContinuousAt g x₀) (hg₀ : g x₀ = (z₀, u₀)) :
    ContinuousAt (fun x => F ((g x).1, (g x).2, h x)) x₀ := by
  rw [ContinuousAt, tendsto_nhds]
  intro W hW hmem
  simp only [hg₀] at hmem
  have key : ∀ᶠ q in 𝓝 (z₀, u₀), ∀ y ∈ (univ : Set I), F (q.1, q.2, y) ∈ W := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have hc : Continuous fun q : (P × I) × I => F (q.1.1, q.1.2, q.2) := by fun_prop
    exact (hc.isOpen_preimage W hW).mem_nhds (by simpa [hF y (h x₀)] using hmem)
  rw [← hg₀] at key
  exact (hg.eventually key).mono fun x hx => hx (h x) trivial

/-- The path-parameter coordinate `(s + t) / 2` of the boundary square. -/
def squareU (s t : I) : I := projI ((s + t) / 2)

/-- The homotopy-parameter coordinate `½ (1 + (t - s) / (1 - |s + t - 1|))` (clamped). -/
def squareV (s t : I) : I := projI ((1 + (t - s) / (1 - |(s : ℝ) + t - 1|)) / 2)

variable {z00 z10 z01 z11 : P → Z}

/-- The boundary square `S (z, s, t) = D (z, (s + t) / 2, v (s, t))`. -/
def boundarySquare {p : PathFamily P Z z00 z10} {b : PathFamily P Z z10 z11}
    {a : PathFamily P Z z00 z01} {r : PathFamily P Z z01 z11}
    (D : PathFamilyHomotopy (p.trans b) (a.trans r)) : C(P × I × I, Z) where
  toFun x := D.ev (x.1, squareU x.2.1 x.2.2, squareV x.2.1 x.2.2)
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun ⟨z₀, s₀, t₀⟩ => ?_
    by_cases hc : 1 - |(s₀ : ℝ) + t₀ - 1| = 0
    · have hcases : (s₀ : ℝ) + t₀ - 1 = 1 ∨ (s₀ : ℝ) + t₀ - 1 = -1 := by
        rcases abs_eq (zero_le_one' ℝ) |>.1 (by linarith) with h | h <;> simp [h]
      refine continuousAt_of_const_fiber D.ev ?_ (fun x : P × I × I => (x.1, squareU x.2.1 x.2.2))
        (fun x : P × I × I => squareV x.2.1 x.2.2) (by unfold squareU; fun_prop) rfl
      intro y y'
      rcases hcases with h | h
      · have : squareU s₀ t₀ = 1 := projI_eq (by simp; linarith)
        rw [this, D.target, D.target]
      · have : squareU s₀ t₀ = 0 := projI_eq (by simp; linarith)
        rw [this, D.source, D.source]
    · have hV : ContinuousAt (fun x : P × I × I => squareV x.2.1 x.2.2) (z₀, s₀, t₀) := by
        unfold squareV
        refine continuous_projI.continuousAt.comp ?_
        have h1 : ContinuousAt (fun x : P × I × I => ((x.2.2 : ℝ) - x.2.1)) (z₀, s₀, t₀) := by
          fun_prop
        have h2 : ContinuousAt (fun x : P × I × I => 1 - |(x.2.1 : ℝ) + x.2.2 - 1|)
            (z₀, s₀, t₀) := by fun_prop
        exact ((h1.div h2 hc).const_add 1).div_const 2
      have hU : Continuous (fun x : P × I × I => squareU x.2.1 x.2.2) := by
        unfold squareU; fun_prop
      exact D.ev.continuous.continuousAt.comp
        (continuousAt_fst.prodMk (hU.continuousAt.prodMk hV))

section sides

variable {p : PathFamily P Z z00 z10} {b : PathFamily P Z z10 z11}
  {a : PathFamily P Z z00 z01} {r : PathFamily P Z z01 z11}
  (D : PathFamilyHomotopy (p.trans b) (a.trans r))

theorem boundarySquare_apply (z : P) (s t : I) :
    boundarySquare D (z, s, t) = D.ev (z, squareU s t, squareV s t) := rfl

theorem boundarySquare_bottom (z : P) (s : I) : boundarySquare D (z, s, 0) = p.ev (z, s) := by
  rw [boundarySquare_apply]
  have hs0 := s.2.1; have hs1 := s.2.2
  by_cases hs : (s : ℝ) = 0
  · have : s = 0 := Subtype.ext hs
    subst this
    rw [show squareU 0 0 = 0 from projI_eq (by simp), D.source, p.source]
  · have hpos : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hs)
    have hV : squareV s 0 = 0 := by
      apply projI_eq
      rw [Icc.coe_zero, abs_of_nonpos (by linarith),
        show (1 : ℝ) - -((s : ℝ) + 0 - 1) = s by ring, zero_sub, neg_div, div_self hs]
      norm_num
    have hU : (squareU s 0 : ℝ) = s / 2 := by
      unfold squareU; rw [coe_projI] <;> simp <;> linarith
    rw [hV, D.start, PathFamily.trans_ev_of_le _ _ _ (by rw [hU]; linarith), hU,
      projI_eq (t := s) (by ring)]

theorem boundarySquare_left (z : P) (t : I) : boundarySquare D (z, 0, t) = a.ev (z, t) := by
  rw [boundarySquare_apply]
  have ht0 := t.2.1; have ht1 := t.2.2
  by_cases ht : (t : ℝ) = 0
  · have : t = 0 := Subtype.ext ht
    subst this
    rw [show squareU 0 0 = 0 from projI_eq (by simp), D.source, a.source]
  · have hpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
    have hV : squareV 0 t = 1 := by
      apply projI_eq
      rw [Icc.coe_zero, Icc.coe_one, abs_of_nonpos (by linarith),
        show (1 : ℝ) - -(0 + (t : ℝ) - 1) = t by ring, sub_zero, div_self ht]
      norm_num
    have hU : (squareU 0 t : ℝ) = t / 2 := by
      unfold squareU; rw [coe_projI] <;> simp <;> linarith
    rw [hV, D.finish, PathFamily.trans_ev_of_le _ _ _ (by rw [hU]; linarith), hU,
      projI_eq (t := t) (by ring)]

theorem boundarySquare_right (z : P) (t : I) : boundarySquare D (z, 1, t) = b.ev (z, t) := by
  rw [boundarySquare_apply]
  have ht0 := t.2.1; have ht1 := t.2.2
  by_cases ht : (t : ℝ) = 1
  · have : t = 1 := Subtype.ext ht
    subst this
    rw [show squareU 1 1 = 1 from projI_eq (by simp), D.target, b.target]
  · have hlt : (t : ℝ) < 1 := lt_of_le_of_ne ht1 ht
    have hV : squareV 1 t = 0 := by
      apply projI_eq
      rw [Icc.coe_zero, Icc.coe_one, abs_of_nonneg (by linarith)]
      have : (1 : ℝ) - (1 + t - 1) ≠ 0 := by linarith
      field_simp
      ring
    have hU : (squareU 1 t : ℝ) = (1 + t) / 2 := by
      unfold squareU; rw [coe_projI] <;> simp <;> linarith
    rw [hV, D.start, PathFamily.trans_ev_of_ge _ _ _ (by rw [hU]; linarith), hU,
      projI_eq (t := t) (by ring)]

theorem boundarySquare_top (z : P) (s : I) : boundarySquare D (z, s, 1) = r.ev (z, s) := by
  rw [boundarySquare_apply]
  have hs0 := s.2.1; have hs1 := s.2.2
  by_cases hs : (s : ℝ) = 1
  · have : s = 1 := Subtype.ext hs
    subst this
    rw [show squareU 1 1 = 1 from projI_eq (by simp), D.target, r.target]
  · have hlt : (s : ℝ) < 1 := lt_of_le_of_ne hs1 hs
    have hV : squareV s 1 = 1 := by
      apply projI_eq
      rw [Icc.coe_one, abs_of_nonneg (by linarith)]
      have : (1 : ℝ) - (s + 1 - 1) ≠ 0 := by linarith
      field_simp
      ring
    have hU : (squareU s 1 : ℝ) = (s + 1) / 2 := by
      unfold squareU; rw [coe_projI] <;> simp <;> linarith
    rw [hV, D.finish, PathFamily.trans_ev_of_ge _ _ _ (by rw [hU]; linarith), hU,
      projI_eq (t := s) (by ring)]

end sides

end StableAdams.ArithmeticFractureSquare.PathModels

end
