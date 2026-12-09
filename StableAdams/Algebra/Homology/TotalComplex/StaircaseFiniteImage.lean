module

public import StableAdams.Algebra.Homology.TotalComplex.Staircase
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The staircase lemma for finite images

For a system of double complexes `X j p q` over a category `J` (`Diag.Staircase`), say that the
columns have **finite images** (`ColFin`) if every `j`, `p`, `q` has a refinement `f : j' ⟶ j` and a
finite set `T` of `(p, q)`-cochains on `j'` such that every column cocycle restricts, modulo a column
coboundary, to an element of `T`. Then the total complex has finite images in every degree
(`totFin`): every `j` has a refinement and a finite set `T` such that every total cocycle restricts,
modulo a total coboundary, to an element of `T`.

The proof is the staircase, with one refinement for each column. A total cocycle vanishing in the
columns `p < m` has a column cocycle as its `(m, n - m)` component. After refinement it agrees with
an element of a finite set up to a column coboundary, which is corrected by a total coboundary
supported in the columns `m, m + 1`. Among the finitely many elements realised by such cocycles,
one chooses a realising total cocycle for each, and the difference vanishes in the columns `≤ m`.
-/

noncomputable section

open CategoryTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open Diag.Staircase

variable {J : Type*} [Category J] {X : J → ℕ → ℕ → Type*} [∀ j p q, AddCommGroup (X j p q)]
  (dh : ∀ j p q, X j p q →+ X j (p + 1) q) (dv : ∀ j p q, X j p q →+ X j p (q + 1))
  (res : ∀ {j j' : J} (_f : j' ⟶ j) (p q : ℕ), X j p q →+ X j' p q)

/-- Column coboundaries (zero in degree `0`). -/
def VB : ∀ {j : J} {p : ℕ} (q : ℕ), X j p q → Prop
  | _, _, 0, x => x = 0
  | j, p, q + 1, x => ∃ w, x = dv j p q w

/-- Total coboundaries (zero in degree `0`). -/
def TB : ∀ {j : J} (n : ℕ), Tot X j n → Prop
  | _, 0, ψ => ψ = 0
  | j, n + 1, ψ => ∃ ω, ψ = δT dh dv j n ω

/-- **The columns have finite images.** -/
def ColFin : Prop :=
  ∀ (j : J) (p q : ℕ), ∃ (j' : J) (f : j' ⟶ j) (T : Set (X j' p q)), T.Finite ∧
    ∀ x : X j p q, dv j p q x = 0 → ∃ t ∈ T, VB dv q (res f p q x - t)

/-- **The total complex has finite images in degree `n`.** -/
def TotFin (n : ℕ) : Prop :=
  ∀ j : J, ∃ (j' : J) (f : j' ⟶ j) (T : Set (Tot X j' n)), T.Finite ∧
    ∀ ψ : Tot X j n, δT dh dv j n ψ = 0 → ∃ t ∈ T, TB dh dv n (resT res f n ψ - t)

/-- Finite images for total cocycles vanishing in the columns `p < m`. -/
def LowFin (n m : ℕ) : Prop :=
  ∀ j : J, ∃ (j' : J) (f : j' ⟶ j) (T : Set (Tot X j' n)), T.Finite ∧
    ∀ ψ : Tot X j n, δT dh dv j n ψ = 0 → (∀ pq : AD n, pq.1.1 < m → ψ pq = 0) →
      ∃ t ∈ T, TB dh dv n (resT res f n ψ - t)

variable {dh dv res}

omit [Category J] in
lemma TB_zero {j : J} (n : ℕ) : TB dh dv (j := j) n 0 := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0, (map_zero _).symm⟩

omit [Category J] in
lemma TB_add {j : J} {n : ℕ} {ψ ψ' : Tot X j n} (h : TB dh dv n ψ) (h' : TB dh dv n ψ') :
    TB dh dv n (ψ + ψ') := by
  cases n with
  | zero => change ψ + ψ' = 0; rw [show ψ = 0 from h, show ψ' = 0 from h', add_zero]
  | succ n =>
    obtain ⟨ω, rfl⟩ := h
    obtain ⟨ω', rfl⟩ := h'
    exact ⟨ω + ω', (map_add _ _ _).symm⟩

variable (hres_dh : ∀ {j j' : J} (f : j' ⟶ j) p q (x : X j p q),
    res f (p + 1) q (dh j p q x) = dh j' p q (res f p q x))
  (hres_dv : ∀ {j j' : J} (f : j' ⟶ j) p q (x : X j p q),
    res f p (q + 1) (dv j p q x) = dv j' p q (res f p q x))
  (hres_comp : ∀ {j j' j'' : J} (g : j'' ⟶ j') (f : j' ⟶ j) p q (x : X j p q),
    res (g ≫ f) p q x = res g p q (res f p q x))
  (hdh : ∀ j p q (x : X j p q), dh j (p + 1) q (dh j p q x) = 0)
  (hdv : ∀ j p q (x : X j p q), dv j p (q + 1) (dv j p q x) = 0)
  (hcomm : ∀ j p q (x : X j p q), dh j p (q + 1) (dv j p q x) = dv j (p + 1) q (dh j p q x))

include hres_dh hres_dv in
lemma TB_resT {j j' : J} (f : j' ⟶ j) {n : ℕ} {ψ : Tot X j n} (h : TB dh dv n ψ) :
    TB dh dv n (resT res f n ψ) := by
  cases n with
  | zero => change resT res f 0 ψ = 0; rw [show ψ = 0 from h, map_zero]
  | succ n =>
    obtain ⟨ω, rfl⟩ := h
    exact ⟨resT res f n ω, resT_δT hres_dh hres_dv f n ω⟩

omit [Category J] in
lemma zsmul_negOnePow_cancel {A : Type*} [AddCommGroup A] (m : ℕ) (a : A) :
    ((-1 : ℤ) ^ m) • ((-1 : ℤ) ^ m) • a = a := by
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

omit [Category J] in
/-- The column-`m` component of a total cocycle vanishing in the columns `p < m` is a column
cocycle. -/
lemma dv_comp_of_low {j : J} (m q : ℕ) (ψ : Tot X j (m + q)) (hψ : δT dh dv j (m + q) ψ = 0)
    (hlow : ∀ pq : AD (m + q), pq.1.1 < m → ψ pq = 0) :
    dv j m q (ψ ⟨(m, q), rfl⟩) = 0 := by
  have h := congrFun hψ ⟨(m, q + 1), by show m + (q + 1) = m + q + 1; omega⟩
  simp only [δT, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at h
  have hh : hc dh ψ m (q + 1) (by show m + (q + 1) = m + q + 1; omega) = 0 := by
    cases m with
    | zero => rfl
    | succ m =>
      change dh j m (q + 1) (ψ ⟨(m, q + 1), _⟩) = 0
      rw [hlow ⟨(m, q + 1), by omega⟩ (by simp), map_zero]
  rw [hh, zero_add] at h
  have h2 : ((-1 : ℤ) ^ m) • ((-1 : ℤ) ^ m) • dv j m q (ψ ⟨(m, q), rfl⟩) = 0 := by
    change ((-1 : ℤ) ^ m) • ((-1 : ℤ) ^ m) •
      vc dv ψ m (q + 1) (by show m + (q + 1) = m + q + 1; omega) = 0
    rw [h, smul_zero]
  rwa [zsmul_negOnePow_cancel] at h2

omit [Category J] in
/-- The coboundary of a cochain supported at `(m, q)` vanishes in the columns `p < m`. -/
lemma δT_place_low {j : J} (m q : ℕ) (w : X j m q) (pq : AD (m + q + 1)) (hp : pq.1.1 < m) :
    δT dh dv j (m + q) (place (⟨(m, q), rfl⟩ : AD (m + q)) w) pq = 0 := by
  obtain ⟨⟨p, r⟩, h⟩ := pq
  simp only at hp
  simp only [δT, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have h1 : hc dh (place (⟨(m, q), rfl⟩ : AD (m + q)) w) p r h = 0 := by
    cases p with
    | zero => rfl
    | succ p =>
      change dh j p r (Pi.single (M := fun pq : AD (m + q) => X j pq.1.1 pq.1.2) ⟨(m, q), rfl⟩ w
        ⟨(p, r), _⟩) = 0
      rw [Pi.single_eq_of_ne (fun e => by
        have := congrArg (fun x : AD (m + q) => x.1.1) e; simp at this; omega), map_zero]
  have h2 : vc dv (place (⟨(m, q), rfl⟩ : AD (m + q)) w) p r h = 0 := by
    cases r with
    | zero => rfl
    | succ r =>
      change dv j p r (Pi.single (M := fun pq : AD (m + q) => X j pq.1.1 pq.1.2) ⟨(m, q), rfl⟩ w
        ⟨(p, r), _⟩) = 0
      rw [Pi.single_eq_of_ne (fun e => by
        have := congrArg (fun x : AD (m + q) => x.1.1) e; simp at this; omega), map_zero]
  rw [h1, h2, smul_zero, add_zero]

omit [Category J] in
/-- The `(m, q + 1)` component of the coboundary of a cochain supported at `(m, q)`. -/
lemma δT_place_self {j : J} (m q : ℕ) (w : X j m q) :
    δT dh dv j (m + q) (place (⟨(m, q), rfl⟩ : AD (m + q)) w)
      ⟨(m, q + 1), by show m + (q + 1) = m + q + 1; omega⟩ =
      ((-1 : ℤ) ^ m) • dv j m q w := by
  simp only [δT, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have h1 : hc dh (place (⟨(m, q), rfl⟩ : AD (m + q)) w) m (q + 1)
      (by show m + (q + 1) = m + q + 1; omega) = 0 := by
    cases m with
    | zero => rfl
    | succ m =>
      change dh j m (q + 1) (Pi.single (M := fun pq : AD (m + 1 + q) => X j pq.1.1 pq.1.2)
        ⟨(m + 1, q), rfl⟩ w ⟨(m, q + 1), _⟩) = 0
      rw [Pi.single_eq_of_ne (fun e => by
        have := congrArg (fun x : AD (m + 1 + q) => x.1.1) e; simp at this), map_zero]
  have h2 : vc dv (place (⟨(m, q), rfl⟩ : AD (m + q)) w) m (q + 1)
      (by show m + (q + 1) = m + q + 1; omega) =
      dv j m q w := by
    change dv j m q (Pi.single (M := fun pq : AD (m + q) => X j pq.1.1 pq.1.2) ⟨(m, q), rfl⟩ w
      ⟨(m, q), _⟩) = dv j m q w
    rw [Pi.single_eq_same]
  rw [h1, h2, zero_add]

include hres_dh hres_dv hdh hdv hcomm in
/-- After the column refinement, the restriction of a total cocycle vanishing in the columns
`p < m` differs by a total coboundary from a total cocycle, still vanishing in those columns, whose
`(m, q)` component lies in the given finite set. -/
lemma exists_corrected {j j₁ : J} (f₁ : j₁ ⟶ j) (m q : ℕ) (ψ : Tot X j (m + q))
    (hψ : δT dh dv j (m + q) ψ = 0) (hlow : ∀ pq : AD (m + q), pq.1.1 < m → ψ pq = 0)
    (t : X j₁ m q) (ht : VB dv q (res f₁ m q (ψ ⟨(m, q), rfl⟩) - t)) :
    ∃ ψ' : Tot X j₁ (m + q), δT dh dv j₁ (m + q) ψ' = 0 ∧
      (∀ pq : AD (m + q), pq.1.1 < m → ψ' pq = 0) ∧ ψ' ⟨(m, q), rfl⟩ = t ∧
      TB dh dv (m + q) (resT res f₁ (m + q) ψ - ψ') := by
  have hrlow : ∀ pq : AD (m + q), pq.1.1 < m → resT res f₁ (m + q) ψ pq = 0 := fun pq hp => by
    change res f₁ _ _ (ψ pq) = 0
    rw [hlow pq hp, map_zero]
  have hrδ : δT dh dv j₁ (m + q) (resT res f₁ (m + q) ψ) = 0 := by
    rw [← resT_δT hres_dh hres_dv, hψ, map_zero]
  cases q with
  | zero =>
    refine ⟨resT res f₁ (m + 0) ψ, hrδ, hrlow, ?_, ?_⟩
    · exact (sub_eq_zero.1 ht)
    · rw [sub_self]; exact TB_zero _
  | succ q =>
    obtain ⟨w, hw⟩ := ht
    obtain ⟨c, hc⟩ : ∃ c : Tot X j₁ (m + q),
        c = place (⟨(m, q), rfl⟩ : AD (m + q)) (((-1 : ℤ) ^ m) • w) := ⟨_, rfl⟩
    have hcs : δT dh dv j₁ (m + q) c ⟨(m, q + 1), by show m + (q + 1) = m + q + 1; omega⟩ =
        dv j₁ m q w := by
      rw [hc, δT_place_self, map_zsmul, zsmul_negOnePow_cancel]
    refine ⟨resT res f₁ (m + (q + 1)) ψ - δT dh dv j₁ (m + q) c, ?_, fun pq hp => ?_, ?_, ?_⟩
    · rw [map_sub, hrδ, zero_sub, neg_eq_zero]
      exact δT_δT hdh hdv hcomm c
    · rw [Pi.sub_apply, hrlow pq hp, hc, δT_place_low m q _ pq hp, sub_zero]
    · rw [Pi.sub_apply, hcs]
      change res f₁ m (q + 1) (ψ ⟨(m, q + 1), _⟩) - _ = t
      rw [← hw]; abel
    · rw [sub_sub_cancel]
      exact ⟨c, rfl⟩

include hres_dh hres_dv hres_comp hdh hdv hcomm in
/-- **The staircase step.** -/
lemma lowFin_step (hC : ColFin dv res) (m q : ℕ) (hP : LowFin dh dv res (m + q) (m + 1)) :
    LowFin dh dv res (m + q) m := by
  classical
  intro j
  obtain ⟨j₁, f₁, T₁, hT₁, hcol⟩ := hC j m q
  let W : X j₁ m q → Prop := fun t => ∃ ψ' : Tot X j₁ (m + q), δT dh dv j₁ (m + q) ψ' = 0 ∧
    (∀ pq : AD (m + q), pq.1.1 < m → ψ' pq = 0) ∧ ψ' ⟨(m, q), rfl⟩ = t
  let wit : X j₁ m q → Tot X j₁ (m + q) := fun t => if h : W t then h.choose else 0
  have hwit : ∀ t, W t → δT dh dv j₁ (m + q) (wit t) = 0 ∧
      (∀ pq : AD (m + q), pq.1.1 < m → wit t pq = 0) ∧ wit t ⟨(m, q), rfl⟩ = t := fun t h => by
    simp only [wit, h, ↓reduceDIte]
    exact h.choose_spec
  obtain ⟨j₂, f₂, T₂, hT₂, hlow₂⟩ := hP j₁
  refine ⟨j₂, f₂ ≫ f₁,
    (fun pr : Tot X j₂ (m + q) × X j₁ m q => pr.1 + resT res f₂ (m + q) (wit pr.2)) ''
      (T₂ ×ˢ {t | t ∈ T₁ ∧ W t}), (Set.Finite.prod hT₂ (hT₁.subset (Set.sep_subset T₁ W))).image _,
    fun ψ hψ hlow => ?_⟩
  obtain ⟨t, ht, hvb⟩ := hcol _ (dv_comp_of_low m q ψ hψ hlow)
  obtain ⟨ψ', hψ'δ, hψ'low, hψ't, hψ'B⟩ :=
    exists_corrected hres_dh hres_dv hdh hdv hcomm f₁ m q ψ hψ hlow t hvb
  have hW : W t := ⟨ψ', hψ'δ, hψ'low, hψ't⟩
  obtain ⟨hwδ, hwlow, hwt⟩ := hwit t hW
  obtain ⟨t₂, ht₂, hB₂⟩ := hlow₂ (ψ' - wit t) (by rw [map_sub, hψ'δ, hwδ, sub_zero])
    (fun pq hp => by
      obtain ⟨⟨p, r⟩, h⟩ := pq
      rw [Pi.sub_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
      · rw [hψ'low _ hp, hwlow _ hp, sub_zero]
      · simp only at hp
        subst hp
        have hr : r = q := by simp at h; omega
        subst hr
        rw [hψ't, hwt, sub_self])
  refine ⟨t₂ + resT res f₂ (m + q) (wit t), ⟨(t₂, t), ⟨ht₂, ht, hW⟩, rfl⟩, ?_⟩
  have e : resT res (f₂ ≫ f₁) (m + q) ψ - (t₂ + resT res f₂ (m + q) (wit t)) =
      (resT res f₂ (m + q) (ψ' - wit t) - t₂) +
        resT res f₂ (m + q) (resT res f₁ (m + q) ψ - ψ') := by
    rw [resT_comp hres_comp, map_sub, map_sub]
    abel
  rw [e]
  exact TB_add hB₂ (TB_resT hres_dh hres_dv f₂ hψ'B)

lemma lowFin_top (n : ℕ) : LowFin dh dv res n (n + 1) := by
  intro j
  refine ⟨j, 𝟙 j, {0}, Set.finite_singleton 0, fun ψ _ hlow => ⟨0, rfl, ?_⟩⟩
  have : ψ = 0 := funext fun pq => hlow pq (by have := pq.2; omega)
  rw [this, map_zero, sub_zero]
  exact TB_zero _

include hres_dh hres_dv hres_comp hdh hdv hcomm in
/-- **The staircase lemma for finite images.** -/
theorem totFin (hC : ColFin dv res) (n : ℕ) : TotFin dh dv res n := by
  have key : ∀ r, r ≤ n + 1 → LowFin dh dv res n (n + 1 - r) := by
    intro r
    induction r with
    | zero => intro _; exact lowFin_top n
    | succ r ih =>
      intro hr
      have hP := ih (by omega)
      obtain ⟨q, hq⟩ : ∃ q, n = (n + 1 - (r + 1)) + q := ⟨r, by omega⟩
      have e : n + 1 - r = (n + 1 - (r + 1)) + 1 := by omega
      rw [e] at hP
      revert hP
      generalize n + 1 - (r + 1) = m at hq ⊢
      subst hq
      exact lowFin_step hres_dh hres_dv hres_comp hdh hdv hcomm hC m q
  intro j
  obtain ⟨j', f, T, hT, h⟩ := key (n + 1) le_rfl j
  exact ⟨j', f, T, hT, fun ψ hψ => h ψ hψ fun pq hp => absurd hp (by omega)⟩

end HolimTot

end StableAdams.EtaleHomotopyType
