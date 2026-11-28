module

public import StableAdams.Topology.Homotopy.Path.BoundarySquare
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Parameterized path calculus: unitors, associator, inverses, cancellation and naturality
-/

open unitInterval Set

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PathModels

variable {P P' Y Y' : Type*} [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace Y]
  [TopologicalSpace Y']

theorem projI_of_nonpos {x : ℝ} (h : x ≤ 0) : projI x = 0 :=
  Subtype.ext (by simp [projI, Set.projIcc_of_le_left _ h])

theorem projI_of_one_le {x : ℝ} (h : 1 ≤ x) : projI x = 1 :=
  Subtype.ext (by simp [projI, Set.projIcc_of_right_le _ h])

/-! ### Clocks -/

/-- Linear interpolation `(t, s) ↦ (1 - s) r₀ t + s r₁ t` of two clocks. -/
def linClock (r₀ r₁ : C(I, I)) : C(I × I, I) :=
  ⟨fun x => projI ((1 - x.2) * r₀ x.1 + x.2 * r₁ x.1), by fun_prop⟩

theorem linClock_zero (r₀ r₁ : C(I, I)) (t : I) : linClock r₀ r₁ (t, 0) = r₀ t :=
  projI_eq (by simp)

theorem linClock_one (r₀ r₁ : C(I, I)) (t : I) : linClock r₀ r₁ (t, 1) = r₁ t :=
  projI_eq (by simp)

theorem linClock_of_eq {r₀ r₁ : C(I, I)} {t c : I} (h₀ : r₀ t = c) (h₁ : r₁ t = c) (s : I) :
    linClock r₀ r₁ (t, s) = c :=
  projI_eq (by rw [h₀, h₁]; ring)

/-- The clock `t ↦ 2t` (clamped). -/
def dblClock : C(I, I) := ⟨fun t => projI (2 * t), by fun_prop⟩

/-- The clock `t ↦ 2t - 1` (clamped). -/
def dblClock' : C(I, I) := ⟨fun t => projI (2 * t - 1), by fun_prop⟩

/-- The associator clock `t ↦ max (t / 2, t - 1/4, 2t - 1)`. -/
def assocClock : C(I, I) := ⟨fun t => projI (max (max (t / 2) (t - 1 / 4)) (2 * t - 1)), by fun_prop⟩

/-- The folding clock `t ↦ min (2t, 2 - 2t)`. -/
def foldClock : C(I, I) := ⟨fun t => projI (min (2 * t) (2 - 2 * t)), by fun_prop⟩

/-! ### Path families -/

namespace PathFamily

variable {y₀ y₁ y₂ y₃ : P → Y}

theorem continuous_source (α : PathFamily P Y y₀ y₁) : Continuous y₀ := by
  have : y₀ = fun p => α.ev (p, 0) := funext fun p => (α.source p).symm
  rw [this]; fun_prop

theorem continuous_target (α : PathFamily P Y y₀ y₁) : Continuous y₁ := by
  have : y₁ = fun p => α.ev (p, 1) := funext fun p => (α.target p).symm
  rw [this]; fun_prop

/-- The constant family at a continuous `y`. -/
def const (y : P → Y) (hy : Continuous y) : PathFamily P Y y y where
  ev := ⟨fun x => y x.1, hy.comp continuous_fst⟩
  source _ := rfl
  target _ := rfl

/-- The reversed family `ᾱ (p, t) = α (p, 1 - t)`. -/
def symm (α : PathFamily P Y y₀ y₁) : PathFamily P Y y₁ y₀ where
  ev := ⟨fun x => α.ev (x.1, σ x.2), by fun_prop⟩
  source p := by simp [α.target]
  target p := by simp [α.source]

/-- Precomposition by a parameter map `f` and postcomposition by `g`. -/
def pullMap (α : PathFamily P Y y₀ y₁) (f : C(P', P)) (g : C(Y, Y')) :
    PathFamily P' Y' (fun p => g (y₀ (f p))) (fun p => g (y₁ (f p))) where
  ev := ⟨fun x => g (α.ev (f x.1, x.2)), by fun_prop⟩
  source p := by simp [α.source]
  target p := by simp [α.target]

/-- `α` is constantly `c p` at every parameter `p ∈ L`. -/
def ConstOn (α : PathFamily P Y y₀ y₁) (L : Set P) (c : P → Y) : Prop :=
  ∀ p ∈ L, ∀ t, α.ev (p, t) = c p

theorem const_ev (y : P → Y) (hy : Continuous y) (p : P) (t : I) :
    (const y hy).ev (p, t) = y p := rfl

theorem symm_ev (α : PathFamily P Y y₀ y₁) (p : P) (t : I) :
    α.symm.ev (p, t) = α.ev (p, σ t) := rfl

theorem pullMap_ev (α : PathFamily P Y y₀ y₁) (f : C(P', P)) (g : C(Y, Y')) (p : P') (t : I) :
    (α.pullMap f g).ev (p, t) = g (α.ev (f p, t)) := rfl

theorem trans_ev_projI_of_le (α : PathFamily P Y y₀ y₁) (β : PathFamily P Y y₁ y₂) (p : P)
    {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 2) :
    (α.trans β).ev (p, projI x) = α.ev (p, projI (2 * x)) := by
  rw [trans_ev_of_le _ _ _ (by rw [coe_projI h0 (by linarith)]; exact h),
    coe_projI h0 (by linarith)]

theorem trans_ev_projI_of_ge (α : PathFamily P Y y₀ y₁) (β : PathFamily P Y y₁ y₂) (p : P)
    {x : ℝ} (h : 1 / 2 ≤ x) (h1 : x ≤ 1) :
    (α.trans β).ev (p, projI x) = β.ev (p, projI (2 * x - 1)) := by
  rw [trans_ev_of_ge _ _ _ (by rw [coe_projI (by linarith) h1]; exact h),
    coe_projI (by linarith) h1]

/-- Concatenation with a constant family on the right is reparametrization by `dblClock`. -/
theorem trans_const_ev (α : PathFamily P Y y₀ y₁) (hy : Continuous y₁) (p : P) (t : I) :
    (α.trans (const y₁ hy)).ev (p, t) = α.ev (p, dblClock t) := by
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [trans_ev_of_le _ _ _ h]; rfl
  · rw [trans_ev_of_ge _ _ _ (by linarith), const_ev,
      show dblClock t = 1 from projI_of_one_le (by linarith), α.target]

/-- Concatenation with a constant family on the left is reparametrization by `dblClock'`. -/
theorem const_trans_ev (α : PathFamily P Y y₀ y₁) (hy : Continuous y₀) (p : P) (t : I) :
    ((const y₀ hy).trans α).ev (p, t) = α.ev (p, dblClock' t) := by
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [trans_ev_of_le _ _ _ h, const_ev,
      show dblClock' t = 0 from projI_of_nonpos (by linarith), α.source]
  · rw [trans_ev_of_ge _ _ _ (by linarith)]; rfl

/-- `α * (β * γ)` is `(α * β) * γ` reparametrized by `assocClock`. -/
theorem trans_assoc_ev (α : PathFamily P Y y₀ y₁) (β : PathFamily P Y y₁ y₂)
    (γ : PathFamily P Y y₂ y₃) (p : P) (t : I) :
    ((α.trans β).trans γ).ev (p, assocClock t) = (α.trans (β.trans γ)).ev (p, t) := by
  have ht0 := t.2.1; have ht1 := t.2.2
  change ((α.trans β).trans γ).ev (p, projI _) = _
  by_cases h1 : (t : ℝ) ≤ 1 / 2
  · rw [show max (max ((t : ℝ) / 2) (t - 1 / 4)) (2 * t - 1) = t / 2 from
        le_antisymm (max_le (max_le (by linarith) (by linarith)) (by linarith))
          (le_max_of_le_left (le_max_left _ _)),
      trans_ev_projI_of_le _ _ _ (by linarith) (by linarith),
      show (2 * ((t : ℝ) / 2)) = t by ring, projI_eq rfl,
      trans_ev_of_le _ _ _ h1, trans_ev_of_le _ _ _ h1]
  by_cases h2 : (t : ℝ) ≤ 3 / 4
  · rw [show max (max ((t : ℝ) / 2) (t - 1 / 4)) (2 * t - 1) = t - 1 / 4 from
        le_antisymm (max_le (max_le (by linarith) (by linarith)) (by linarith))
          (le_max_of_le_left (le_max_right _ _)),
      trans_ev_projI_of_le _ _ _ (by linarith) (by linarith),
      trans_ev_projI_of_ge _ _ _ (by linarith) (by linarith),
      trans_ev_of_ge _ _ _ (by linarith),
      trans_ev_projI_of_le _ _ _ (by linarith) (by linarith)]
    congr 3; ring
  · rw [show max (max ((t : ℝ) / 2) (t - 1 / 4)) (2 * t - 1) = 2 * t - 1 from
        le_antisymm (max_le (max_le (by linarith) (by linarith)) (by linarith))
          (le_max_right _ _),
      trans_ev_projI_of_ge _ _ _ (by linarith) (by linarith),
      trans_ev_of_ge _ _ _ (by linarith),
      trans_ev_projI_of_ge _ _ _ (by linarith) (by linarith)]

theorem symm_projI_dbl' (t : I) (h : 1 / 2 ≤ (t : ℝ)) :
    σ (projI (2 * t - 1)) = projI (min (2 * t) (2 - 2 * t)) := by
  have ht1 := t.2.2
  apply Subtype.ext
  rw [coe_symm_eq, coe_projI (by linarith) (by linarith), min_eq_right (by linarith),
    coe_projI (by linarith) (by linarith)]
  ring

/-- `α * ᾱ` is `α` reparametrized by `foldClock`. -/
theorem trans_symm_ev (α : PathFamily P Y y₀ y₁) (p : P) (t : I) :
    (α.trans α.symm).ev (p, t) = α.ev (p, foldClock t) := by
  change _ = α.ev (p, projI _)
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [trans_ev_of_le _ _ _ h, min_eq_left (by linarith)]
  · rw [trans_ev_of_ge _ _ _ (by linarith), symm_ev, symm_projI_dbl' t (by linarith)]

/-- `ᾱ * α` is `ᾱ` reparametrized by `foldClock`. -/
theorem symm_trans_ev (α : PathFamily P Y y₀ y₁) (p : P) (t : I) :
    (α.symm.trans α).ev (p, t) = α.symm.ev (p, foldClock t) := by
  change _ = α.symm.ev (p, projI _)
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [trans_ev_of_le _ _ _ h, min_eq_left (by linarith)]
  · rw [trans_ev_of_ge _ _ _ (by linarith), symm_ev, ← symm_projI_dbl' t (by linarith),
      symm_symm]

/-! #### Compatibility with `pullMap` and constancy -/

variable {f : C(P', P)} {g : C(Y, Y')} {w₀ w₁ w₂ : P' → Y'}

theorem ConstOn.trans {α : PathFamily P Y y₀ y₁} {β : PathFamily P Y y₁ y₂} {L : Set P}
    {c : P → Y} (hα : α.ConstOn L c) (hβ : β.ConstOn L c) : (α.trans β).ConstOn L c := by
  intro p hp t
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [trans_ev_of_le _ _ _ h, hα p hp]
  · rw [trans_ev_of_ge _ _ _ (by linarith), hβ p hp]

theorem ConstOn.symm {α : PathFamily P Y y₀ y₁} {L : Set P} {c : P → Y} (hα : α.ConstOn L c) :
    α.symm.ConstOn L c :=
  fun p hp _ => hα p hp _

end PathFamily

/-! ### Homotopies of path families -/

namespace PathFamilyHomotopy

open PathFamily

variable {y₀ y₁ y₂ y₃ : P → Y}

/-- The homotopy `H` is constantly `c p` at every parameter `p ∈ L`. -/
def ConstOn {α β : PathFamily P Y y₀ y₁} (H : PathFamilyHomotopy α β) (L : Set P)
    (c : P → Y) : Prop :=
  ∀ p ∈ L, ∀ t s, H.ev (p, t, s) = c p

/-- The constant homotopy. -/
def refl (α : PathFamily P Y y₀ y₁) : PathFamilyHomotopy α α where
  ev := ⟨fun x => α.ev (x.1, x.2.1), by fun_prop⟩
  start _ _ := rfl
  finish _ _ := rfl
  source p _ := α.source p
  target p _ := α.target p

/-- The reversed homotopy. -/
def symm {α β : PathFamily P Y y₀ y₁} (H : PathFamilyHomotopy α β) : PathFamilyHomotopy β α where
  ev := ⟨fun x => H.ev (x.1, x.2.1, σ x.2.2), by fun_prop⟩
  start p t := by simp [H.finish]
  finish p t := by simp [H.start]
  source p _ := H.source p _
  target p _ := H.target p _

/-- Vertical composition of homotopies (`H` first). -/
def trans {α β γ : PathFamily P Y y₀ y₁} (H : PathFamilyHomotopy α β)
    (K : PathFamilyHomotopy β γ) : PathFamilyHomotopy α γ where
  ev := ⟨fun x => if (x.2.2 : ℝ) ≤ 1 / 2 then H.ev (x.1, x.2.1, projI (2 * x.2.2))
      else K.ev (x.1, x.2.1, projI (2 * x.2.2 - 1)), by
    apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
    intro x hx
    rw [hx, projI_eq (t := 1) (by norm_num), projI_eq (t := 0) (by norm_num), H.finish,
      K.start]⟩
  start p t := by
    simp only [ContinuousMap.coe_mk, Icc.coe_zero]
    rw [ite_eq_left (by norm_num), projI_eq (t := 0) (by norm_num), H.start]
  finish p t := by
    simp only [ContinuousMap.coe_mk, Icc.coe_one]
    rw [ite_eq_right (by norm_num), projI_eq (t := 1) (by norm_num), K.finish]
  source p s := by
    simp only [ContinuousMap.coe_mk]; split_ifs <;> simp [H.source, K.source]
  target p s := by
    simp only [ContinuousMap.coe_mk]; split_ifs <;> simp [H.target, K.target]

/-- Horizontal composition: `α ≃ α'` and `β ≃ β'` give `α * β ≃ α' * β'`. -/
def transCongr {α α' : PathFamily P Y y₀ y₁} {β β' : PathFamily P Y y₁ y₂}
    (H : PathFamilyHomotopy α α') (K : PathFamilyHomotopy β β') :
    PathFamilyHomotopy (α.trans β) (α'.trans β') where
  ev := ⟨fun x => if (x.2.1 : ℝ) ≤ 1 / 2 then H.ev (x.1, projI (2 * x.2.1), x.2.2)
      else K.ev (x.1, projI (2 * x.2.1 - 1), x.2.2), by
    apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
    intro x hx
    rw [hx, projI_eq (t := 1) (by norm_num), projI_eq (t := 0) (by norm_num), H.target,
      K.source]⟩
  start p t := by
    simp only [ContinuousMap.coe_mk]
    by_cases h : (t : ℝ) ≤ 1 / 2
    · rw [ite_eq_left h, H.start, trans_ev_of_le _ _ _ h]
    · rw [ite_eq_right h, K.start, trans_ev_of_ge _ _ _ (by linarith)]
  finish p t := by
    simp only [ContinuousMap.coe_mk]
    by_cases h : (t : ℝ) ≤ 1 / 2
    · rw [ite_eq_left h, H.finish, trans_ev_of_le _ _ _ h]
    · rw [ite_eq_right h, K.finish, trans_ev_of_ge _ _ _ (by linarith)]
  source p s := by
    simp only [ContinuousMap.coe_mk, Icc.coe_zero]
    rw [ite_eq_left (by norm_num), projI_eq (t := 0) (by norm_num), H.source]
  target p s := by
    simp only [ContinuousMap.coe_mk, Icc.coe_one]
    rw [ite_eq_right (by norm_num), projI_eq (t := 1) (by norm_num), K.target]

/-- Reparametrization homotopy: a clock family `r : I × I → I` turns one family `α` into an
endpoint-fixed homotopy between its reparametrizations by `r (·, 0)` and `r (·, 1)`. -/
def reparam {w₀ w₁ : P → Y} {β γ : PathFamily P Y y₀ y₁} (α : PathFamily P Y w₀ w₁)
    (r : C(I × I, I)) (hsrc : ∀ p s, α.ev (p, r (0, s)) = y₀ p)
    (htgt : ∀ p s, α.ev (p, r (1, s)) = y₁ p) (hβ : ∀ p t, α.ev (p, r (t, 0)) = β.ev (p, t))
    (hγ : ∀ p t, α.ev (p, r (t, 1)) = γ.ev (p, t)) : PathFamilyHomotopy β γ where
  ev := ⟨fun x => α.ev (x.1, r (x.2.1, x.2.2)), by fun_prop⟩
  start := hβ
  finish := hγ
  source := hsrc
  target := htgt

theorem reparam_ev {w₀ w₁ : P → Y} {β γ : PathFamily P Y y₀ y₁} (α : PathFamily P Y w₀ w₁)
    (r : C(I × I, I)) (hsrc htgt hβ hγ) (p : P) (t s : I) :
    (reparam (β := β) (γ := γ) α r hsrc htgt hβ hγ).ev (p, t, s) = α.ev (p, r (t, s)) := rfl

/-- Right unitor `α * const ≃ α`. -/
def rightUnitor (α : PathFamily P Y y₀ y₁) :
    PathFamilyHomotopy (α.trans (const y₁ α.continuous_target)) α :=
  reparam α (linClock dblClock (ContinuousMap.id I))
    (fun p s => by
      rw [linClock_of_eq (c := 0) (projI_eq (by simp)) rfl, α.source])
    (fun p s => by
      rw [linClock_of_eq (c := 1) (projI_of_one_le (by simp)) rfl, α.target])
    (fun p t => by rw [linClock_zero, trans_const_ev])
    (fun p t => by rw [linClock_one]; rfl)

/-- Left unitor `const * α ≃ α`. -/
def leftUnitor (α : PathFamily P Y y₀ y₁) :
    PathFamilyHomotopy ((const y₀ α.continuous_source).trans α) α :=
  reparam α (linClock dblClock' (ContinuousMap.id I))
    (fun p s => by
      rw [linClock_of_eq (c := 0) (projI_of_nonpos (by simp)) rfl, α.source])
    (fun p s => by
      rw [linClock_of_eq (c := 1) (projI_eq (by norm_num)) rfl, α.target])
    (fun p t => by rw [linClock_zero, const_trans_ev])
    (fun p t => by rw [linClock_one]; rfl)

/-- Associator `(α * β) * γ ≃ α * (β * γ)`. -/
def assoc (α : PathFamily P Y y₀ y₁) (β : PathFamily P Y y₁ y₂) (γ : PathFamily P Y y₂ y₃) :
    PathFamilyHomotopy ((α.trans β).trans γ) (α.trans (β.trans γ)) :=
  reparam ((α.trans β).trans γ) (linClock (ContinuousMap.id I) assocClock)
    (fun p s => by
      rw [linClock_of_eq (c := 0) rfl (projI_eq (by norm_num)), PathFamily.source])
    (fun p s => by
      rw [linClock_of_eq (c := 1) rfl (projI_eq (by norm_num)), PathFamily.target])
    (fun p t => by rw [linClock_zero]; rfl)
    (fun p t => by rw [linClock_one, trans_assoc_ev])

/-- The contraction `α * ᾱ ≃ const_{y₀}`. -/
def transSymm (α : PathFamily P Y y₀ y₁) :
    PathFamilyHomotopy (α.trans α.symm) (const y₀ α.continuous_source) :=
  reparam α (linClock foldClock (ContinuousMap.const I 0))
    (fun p s => by
      rw [linClock_of_eq (c := 0) (projI_eq (by norm_num)) rfl, α.source])
    (fun p s => by
      rw [linClock_of_eq (c := 0) (projI_eq (by norm_num)) rfl, α.source])
    (fun p t => by rw [linClock_zero, trans_symm_ev])
    (fun p t => by rw [linClock_one, ContinuousMap.const_apply, α.source]; rfl)

/-- The contraction `ᾱ * α ≃ const_{y₁}`. -/
def symmTrans (α : PathFamily P Y y₀ y₁) :
    PathFamilyHomotopy (α.symm.trans α) (const y₁ α.continuous_target) :=
  reparam α.symm (linClock foldClock (ContinuousMap.const I 0))
    (fun p s => by
      rw [linClock_of_eq (c := 0) (projI_eq (by norm_num)) rfl, α.symm.source])
    (fun p s => by
      rw [linClock_of_eq (c := 0) (projI_eq (by norm_num)) rfl, α.symm.source])
    (fun p t => by rw [linClock_zero, symm_trans_ev])
    (fun p t => by rw [linClock_one, ContinuousMap.const_apply, α.symm.source]; rfl)

/-- Cancellation of a common suffix: from `u * α ≃ v * α` an explicit `u ≃ v`. -/
def cancelRight {u v : PathFamily P Y y₀ y₁} (α : PathFamily P Y y₁ y₂)
    (D : PathFamilyHomotopy (u.trans α) (v.trans α)) : PathFamilyHomotopy u v :=
  (rightUnitor u).symm.trans <| ((refl u).transCongr (transSymm α).symm).trans <|
    (assoc u α α.symm).symm.trans <| (D.transCongr (refl α.symm)).trans <|
      (assoc v α α.symm).trans <| ((refl v).transCongr (transSymm α)).trans (rightUnitor v)

/-! #### Square routes and naturality -/

section Square

variable {z00 z10 z01 z11 : P → Y} {bot : PathFamily P Y z00 z10}
  {right : PathFamily P Y z10 z11} {left : PathFamily P Y z00 z01} {top : PathFamily P Y z01 z11}

/-- A jointly continuous square `Q : P × I × I → Y` with sides `bot`, `right`, `left`, `top`
gives the endpoint-fixed homotopy `bot * right ≃ left * top` that moves the route linearly from
"bottom then right" to "left then top". -/
def squareHomotopy (Q : C(P × I × I, Y)) (hb : ∀ p x, Q (p, x, 0) = bot.ev (p, x))
    (hr : ∀ p y, Q (p, 1, y) = right.ev (p, y)) (hl : ∀ p y, Q (p, 0, y) = left.ev (p, y))
    (ht : ∀ p x, Q (p, x, 1) = top.ev (p, x)) :
    PathFamilyHomotopy (bot.trans right) (left.trans top) where
  ev := ⟨fun x => Q (x.1, linClock dblClock dblClock' x.2, linClock dblClock' dblClock x.2),
    by fun_prop⟩
  start p t := by
    simp only [ContinuousMap.coe_mk, linClock_zero]
    by_cases h : (t : ℝ) ≤ 1 / 2
    · rw [show dblClock' t = 0 from projI_of_nonpos (by linarith), hb, trans_ev_of_le _ _ _ h]
      rfl
    · rw [show dblClock t = 1 from projI_of_one_le (by linarith), hr,
        trans_ev_of_ge _ _ _ (by linarith)]
      rfl
  finish p t := by
    simp only [ContinuousMap.coe_mk, linClock_one]
    by_cases h : (t : ℝ) ≤ 1 / 2
    · rw [show dblClock' t = 0 from projI_of_nonpos (by linarith), hl, trans_ev_of_le _ _ _ h]
      rfl
    · rw [show dblClock t = 1 from projI_of_one_le (by linarith), ht,
        trans_ev_of_ge _ _ _ (by linarith)]
      rfl
  source p s := by
    have h₀ : dblClock 0 = 0 := projI_eq (by simp)
    have h₀' : dblClock' 0 = 0 := projI_of_nonpos (by simp)
    simp only [ContinuousMap.coe_mk]
    rw [linClock_of_eq h₀ h₀', linClock_of_eq h₀' h₀, hb, bot.source]
  target p s := by
    have h₁ : dblClock 1 = 1 := projI_of_one_le (by simp)
    have h₁' : dblClock' 1 = 1 := projI_eq (by norm_num)
    simp only [ContinuousMap.coe_mk]
    rw [linClock_of_eq h₁ h₁', linClock_of_eq h₁' h₁, hr, right.target]

theorem squareHomotopy_ev (Q : C(P × I × I, Y)) (hb hr hl ht) (p : P) (t s : I) :
    (squareHomotopy (bot := bot) (right := right) (left := left) (top := top) Q hb hr hl ht).ev
      (p, t, s) = Q (p, linClock dblClock dblClock' (t, s), linClock dblClock' dblClock (t, s)) :=
  rfl

end Square

section Naturality

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- The family `p ↦ F_p ∘ ρ_p`. -/
def _root_.StableAdams.ArithmeticFractureSquare.PathModels.PathFamily.compMap (F : C(P × A, B)) {a b : P → A}
    (ρ : PathFamily P A a b) : PathFamily P B (fun p => F (p, a p)) (fun p => F (p, b p)) where
  ev := ⟨fun x => F (x.1, ρ.ev x), by fun_prop⟩
  source p := by simp [ρ.source]
  target p := by simp [ρ.target]

/-- The homotopy track `p ↦ H_p (a_p, ·)` from `F_p (a_p)` to `G_p (a_p)`. -/
def _root_.StableAdams.ArithmeticFractureSquare.PathModels.PathFamily.track {F G : C(P × A, B)} (H : C(P × A × I, B))
    (hF : ∀ p x, H (p, x, 0) = F (p, x)) (hG : ∀ p x, H (p, x, 1) = G (p, x)) (a : P → A)
    (ha : Continuous a) : PathFamily P B (fun p => F (p, a p)) (fun p => G (p, a p)) where
  ev := ⟨fun x => H (x.1, a x.1, x.2), by fun_prop⟩
  source p := hF _ _
  target p := hG _ _

/-- Naturality of a parameterized homotopy `H_p : F_p ≃ G_p` along a path family `ρ_p` from
`a_p` to `b_p`: `(F_p ρ_p) * H_p(b_p) ≃ H_p(a_p) * (G_p ρ_p)`, endpoint-fixed and jointly
continuous. -/
def naturality {F G : C(P × A, B)} (H : C(P × A × I, B)) (hF : ∀ p x, H (p, x, 0) = F (p, x))
    (hG : ∀ p x, H (p, x, 1) = G (p, x)) {a b : P → A} (ρ : PathFamily P A a b) :
    PathFamilyHomotopy ((ρ.compMap F).trans (PathFamily.track H hF hG b ρ.continuous_target))
      ((PathFamily.track H hF hG a ρ.continuous_source).trans (ρ.compMap G)) :=
  squareHomotopy ⟨fun x => H (x.1, ρ.ev (x.1, x.2.1), x.2.2), by fun_prop⟩
    (fun p x => hF _ _) (fun p y => by simp [ρ.target]; rfl)
    (fun p y => by simp [ρ.source]; rfl) (fun p x => hG _ _)

theorem naturality_ev {F G : C(P × A, B)} (H : C(P × A × I, B)) (hF hG) {a b : P → A}
    (ρ : PathFamily P A a b) (p : P) (t s : I) :
    (naturality (F := F) (G := G) H hF hG ρ).ev (p, t, s) =
      H (p, ρ.ev (p, linClock dblClock dblClock' (t, s)), linClock dblClock' dblClock (t, s)) :=
  rfl

end Naturality

/-! #### Compatibility with external parameters and postcomposition -/

/-- Precomposition by a parameter map `f` and postcomposition by `g`. -/
def pullMap {α β : PathFamily P Y y₀ y₁} (H : PathFamilyHomotopy α β) (f : C(P', P))
    (g : C(Y, Y')) : PathFamilyHomotopy (α.pullMap f g) (β.pullMap f g) where
  ev := ⟨fun x => g (H.ev (f x.1, x.2)), by fun_prop⟩
  start p t := by simp [PathFamily.pullMap, H.start]
  finish p t := by simp [PathFamily.pullMap, H.finish]
  source p s := by simp [H.source]
  target p s := by simp [H.target]

theorem pullMap_ev {α β : PathFamily P Y y₀ y₁} (H : PathFamilyHomotopy α β) (f : C(P', P))
    (g : C(Y, Y')) (p : P') (t s : I) : (H.pullMap f g).ev (p, t, s) = g (H.ev (f p, t, s)) :=
  rfl

/-! #### Constancy on parameter loci -/

section Const

variable {L : Set P} {c : P → Y}

theorem ConstOn.refl {α : PathFamily P Y y₀ y₁} (hα : α.ConstOn L c) : (refl α).ConstOn L c :=
  fun p hp t _ => hα p hp t

theorem ConstOn.symm {α β : PathFamily P Y y₀ y₁} {H : PathFamilyHomotopy α β}
    (hH : H.ConstOn L c) : H.symm.ConstOn L c :=
  fun p hp t _ => hH p hp t _

theorem ConstOn.trans {α β γ : PathFamily P Y y₀ y₁} {H : PathFamilyHomotopy α β}
    {K : PathFamilyHomotopy β γ} (hH : H.ConstOn L c) (hK : K.ConstOn L c) :
    (H.trans K).ConstOn L c := by
  intro p hp t s
  simp only [PathFamilyHomotopy.trans, ContinuousMap.coe_mk]
  split_ifs
  · exact hH p hp _ _
  · exact hK p hp _ _

theorem ConstOn.transCongr {α α' : PathFamily P Y y₀ y₁} {β β' : PathFamily P Y y₁ y₂}
    {H : PathFamilyHomotopy α α'} {K : PathFamilyHomotopy β β'} (hH : H.ConstOn L c)
    (hK : K.ConstOn L c) : (H.transCongr K).ConstOn L c := by
  intro p hp t s
  simp only [PathFamilyHomotopy.transCongr, ContinuousMap.coe_mk]
  split_ifs
  · exact hH p hp _ _
  · exact hK p hp _ _

theorem ConstOn.reparam {w₀ w₁ : P → Y} {β γ : PathFamily P Y y₀ y₁} {α : PathFamily P Y w₀ w₁}
    (hα : α.ConstOn L c) (r : C(I × I, I)) (hsrc htgt hβ hγ) :
    (reparam (β := β) (γ := γ) α r hsrc htgt hβ hγ).ConstOn L c :=
  fun p hp _ _ => hα p hp _

theorem ConstOn.rightUnitor {α : PathFamily P Y y₀ y₁} (hα : α.ConstOn L c) :
    (rightUnitor α).ConstOn L c :=
  ConstOn.reparam hα _ _ _ _ _

theorem ConstOn.leftUnitor {α : PathFamily P Y y₀ y₁} (hα : α.ConstOn L c) :
    (leftUnitor α).ConstOn L c :=
  ConstOn.reparam hα _ _ _ _ _

theorem ConstOn.assoc {α : PathFamily P Y y₀ y₁} {β : PathFamily P Y y₁ y₂}
    {γ : PathFamily P Y y₂ y₃} (hα : α.ConstOn L c) (hβ : β.ConstOn L c) (hγ : γ.ConstOn L c) :
    (assoc α β γ).ConstOn L c :=
  ConstOn.reparam ((hα.trans hβ).trans hγ) _ _ _ _ _

theorem ConstOn.transSymm {α : PathFamily P Y y₀ y₁} (hα : α.ConstOn L c) :
    (transSymm α).ConstOn L c :=
  ConstOn.reparam hα _ _ _ _ _

theorem ConstOn.symmTrans {α : PathFamily P Y y₀ y₁} (hα : α.ConstOn L c) :
    (symmTrans α).ConstOn L c :=
  ConstOn.reparam hα.symm _ _ _ _ _

theorem ConstOn.cancelRight {u v : PathFamily P Y y₀ y₁} {α : PathFamily P Y y₁ y₂}
    {D : PathFamilyHomotopy (u.trans α) (v.trans α)} (hu : u.ConstOn L c) (hv : v.ConstOn L c)
    (hα : α.ConstOn L c) (hD : D.ConstOn L c) : (cancelRight α D).ConstOn L c :=
  (ConstOn.rightUnitor hu).symm.trans <|
    ((ConstOn.refl hu).transCongr (ConstOn.transSymm hα).symm).trans <|
    (ConstOn.assoc hu hα hα.symm).symm.trans <| (hD.transCongr (ConstOn.refl hα.symm)).trans <|
    (ConstOn.assoc hv hα hα.symm).trans <|
    ((ConstOn.refl hv).transCongr (ConstOn.transSymm hα)).trans (ConstOn.rightUnitor hv)

/-- The naturality homotopy is constant wherever `ρ` is constant and the track `H_p(a_p, ·)` is
constant. -/
theorem ConstOn.naturality {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {L : Set P} {c : P → B} {F G : C(P × A, B)} {H : C(P × A × I, B)}
    {hF : ∀ p x, H (p, x, 0) = F (p, x)} {hG : ∀ p x, H (p, x, 1) = G (p, x)} {a b : P → A}
    {ρ : PathFamily P A a b} (hρ : ρ.ConstOn L a) (hH : ∀ p ∈ L, ∀ s, H (p, a p, s) = c p) :
    (naturality H hF hG ρ).ConstOn L c := by
  intro p hp t s
  rw [naturality_ev, hρ p hp, hH p hp]

end Const

end PathFamilyHomotopy

end StableAdams.ArithmeticFractureSquare.PathModels

end
