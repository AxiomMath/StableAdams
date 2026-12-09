module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Rotation
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.Level.UnitaryOfArrow
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pushing frames along arrows of `𝒯`

A frame of an object `(m, n)` of `𝒯` is an isometry `V : ℂ^m → ℂ^∞`, a value matrix with `V* V = 1`. An arrow
`f = (α, 1, φ) : (m, n) → (M, N)` of `𝒯` adds `c = N − n` lines. The pushed frame is

  **`framePush f V = sh_c(V) α* + E φ*`**,

where `sh_c` shifts the ambient coordinates by `c` (`shV`) and `E = eW n N` sends the new coordinate `j ∈ [n, N)` to the
ambient line `N − 1 − j < c`.

* **`framePush_iso`**: `framePush f V` is an isometry `ℂ^M → ℂ^∞`;
* **`framePush_proj`**: its range projection is the range projection of `V` with `c` unit lines prepended,
  `preP c (V V*)` (the `c`-fold prepend-unit stabilization `preFun`);
* **`framePush_sId`**, **`framePush_comp`**: identities push trivially, and pushing is functorial along the
  composition of `𝒯`.
-/

noncomputable section

open Finset

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.Graded

/-! ### Shifts, new lines and prepended projections -/

/-- Shift of the ambient (row) coordinates by `c`. -/
def shV (c : ℕ) (V : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ := fun i j => if c ≤ i then V (i - c) j else 0

/-- The new lines of an arrow `(m, n) → (M, N)`: `j ∈ [n, N) ↦ N − 1 − j`. -/
def eW (n N : ℕ) : ℕ → ℕ → ℂ := fun i j => if n ≤ j ∧ j < N ∧ i + j + 1 = N then 1 else 0

/-- **`c` unit lines prepended** to a square value matrix. -/
def preP (c : ℕ) (P : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ := fun i j =>
  if i < c ∨ j < c then (if i = j then 1 else 0) else P (i - c) (j - c)

theorem shV_zero (V : ℕ → ℕ → ℂ) : shV 0 V = V := by funext i j; simp [shV]

theorem shV_shV (c c' : ℕ) (V : ℕ → ℕ → ℂ) : shV c' (shV c V) = shV (c + c') V := by
  funext i j
  simp only [shV]
  by_cases h1 : c + c' ≤ i
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h1]
    congr 1; omega
  · rw [ite_eq_right h1]
    split_ifs <;> first | rfl | (exfalso; omega)

theorem shV_add (c : ℕ) (X Y : ℕ → ℕ → ℂ) : shV c (X + Y) = shV c X + shV c Y := by
  funext i j; simp only [shV, Pi.add_apply]; split_ifs <;> simp

theorem shV_mmV (c k : ℕ) (X Y : ℕ → ℕ → ℂ) : shV c (mmV k X Y) = mmV k (shV c X) Y := by
  funext i j
  simp only [shV, mmV]
  split_ifs <;> simp

theorem RS_shV {R m c : ℕ} {V : ℕ → ℕ → ℂ} (h : RS R m V) : RS (c + R) m (shV c V) := fun i j hij => by
  simp only [shV]
  split_ifs with hc
  · exact h _ _ (by omega)
  · rfl

theorem RS_eW (n N : ℕ) : RS (N - n) N (eW n N) := fun i j hij => by
  simp only [eW]; rw [ite_eq_right]; omega

/-! ### Inner products -/

/-- **Shifting preserves inner products.** -/
theorem mmV_shV (c R : ℕ) (V W : ℕ → ℕ → ℂ) :
    mmV (c + R) (ctV (shV c V)) (shV c W) = mmV R (ctV V) W := by
  funext j l
  simp only [mmV, ctV, Finset.sum_range_add]
  have h0 : ∑ x ∈ range c, star (shV c V x j) * shV c W x l = 0 :=
    Finset.sum_eq_zero fun x hx => by
      have := Finset.mem_range.1 hx
      simp [shV, show ¬ c ≤ x by omega]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [shV]

theorem mmV_shV_eW (S c n N : ℕ) (hc : c = N - n) (V : ℕ → ℕ → ℂ) : mmV S (ctV (shV c V)) (eW n N) = 0 := by
  funext j l
  simp only [mmV, ctV, Pi.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [shV, eW]
  split_ifs <;> first | (exfalso; omega) | simp

theorem mmV_eW_shV (S c n N : ℕ) (hc : c = N - n) (V : ℕ → ℕ → ℂ) : mmV S (ctV (eW n N)) (shV c V) = 0 := by
  have := congrArg ctV (mmV_shV_eW S c n N hc V)
  rwa [ctV_mmV, ctV_ctV, ctV_zero] at this

theorem star_eW (n N i j : ℕ) : star (eW n N i j) = eW n N i j := by
  simp only [eW]; split_ifs <;> simp

/-- The inner products of the new lines. -/
theorem sum_eW_col {S n N : ℕ} (hS : N - n ≤ S) (j l : ℕ) :
    ∑ x ∈ range S, eW n N x j * eW n N x l = if n ≤ j ∧ j < N ∧ j = l then 1 else 0 := by
  by_cases hj : n ≤ j ∧ j < N
  · rw [Finset.sum_eq_single (N - 1 - j)]
    · simp only [eW]
      by_cases hjl : j = l
      · subst hjl
        rw [ite_eq_left ⟨hj.1, hj.2, by omega⟩, ite_eq_left ⟨hj.1, hj.2, rfl⟩, mul_one]
      · rw [ite_eq_right (show ¬(n ≤ j ∧ j < N ∧ j = l) from fun h => hjl h.2.2)]
        by_cases h2 : n ≤ l ∧ l < N ∧ N - 1 - j + l + 1 = N
        · exact absurd (by omega : j = l) hjl
        · rw [ite_eq_right h2, mul_zero]
    · intro x _ hx
      simp only [eW]
      rw [ite_eq_right (fun h => hx (by omega)), zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [Finset.sum_eq_zero fun x _ => by simp only [eW]; rw [ite_eq_right (fun h => hj ⟨h.1, h.2.1⟩), zero_mul]]
    rw [ite_eq_right (fun h => hj ⟨h.1, h.2.1⟩)]

/-- **The new lines are orthonormal**: `E* E + 1_n = 1_N`. -/
theorem eW_ct_eW {S n N : ℕ} (hn : n ≤ N) (hS : N - n ≤ S) :
    mmV S (ctV (eW n N)) (eW n N) + idV n = idV N := by
  funext j l
  simp only [Pi.add_apply, mmV, ctV, star_eW]
  rw [sum_eW_col hS j l]
  simp only [idV]
  split_ifs <;> first | (exfalso; omega) | simp_all | omega

/-- The outer products of the new lines. -/
theorem sum_eW_row {n N : ℕ} (hn : n ≤ N) (i k : ℕ) :
    ∑ x ∈ range N, eW n N i x * eW n N k x = if i < N - n ∧ i = k then 1 else 0 := by
  by_cases hi : i < N - n
  · rw [Finset.sum_eq_single (N - 1 - i)]
    · simp only [eW]
      by_cases hik : i = k
      · subst hik
        rw [ite_eq_left ⟨by omega, by omega, by omega⟩, ite_eq_left ⟨hi, rfl⟩, mul_one]
      · rw [ite_eq_right (show ¬(i < N - n ∧ i = k) from fun h => hik h.2)]
        by_cases h2 : n ≤ N - 1 - i ∧ N - 1 - i < N ∧ k + (N - 1 - i) + 1 = N
        · exact absurd (by omega : i = k) hik
        · rw [ite_eq_right h2, mul_zero]
    · intro x _ hx
      simp only [eW]
      rw [ite_eq_right (fun h => hx (by omega)), zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [Finset.sum_eq_zero fun x _ => by simp only [eW]; rw [ite_eq_right (fun h => hi (by omega)), zero_mul]]
    rw [ite_eq_right (fun h => hi h.1)]

/-- **The new lines span the first `c` ambient lines**: `E E* = 1_c`. -/
theorem eW_eW_ct {n N : ℕ} (hn : n ≤ N) : mmV N (eW n N) (ctV (eW n N)) = idV (N - n) := by
  funext i k
  simp only [mmV, ctV, star_eW]
  rw [sum_eW_row hn i k]
  simp only [idV]
  split_ifs <;> first | (exfalso; omega) | simp_all | omega

/-- **Range projection of a shifted frame.** -/
theorem shV_proj (c m : ℕ) (V : ℕ → ℕ → ℂ) :
    mmV m (shV c V) (ctV (shV c V)) + idV c = preP c (mmV m V (ctV V)) := by
  funext i k
  simp only [Pi.add_apply, mmV, ctV, shV, idV, preP]
  by_cases hi : c ≤ i <;> by_cases hk : c ≤ k
  · rw [ite_eq_right (by omega), add_zero, ite_eq_right (by omega)]
    simp [hi, hk]
  · rw [ite_eq_left (Or.inr (by omega))]
    simp [hi, hk, show i ≠ k by omega, show ¬ i < c by omega]
  · rw [ite_eq_left (Or.inl (by omega))]
    simp [hi, hk, show i ≠ k by omega]
  · rw [ite_eq_left (Or.inl (by omega))]
    by_cases hik : i = k
    · subst hik; simp [hi, show i < c by omega]
    · simp [hi, hk, hik]

/-! ### The pushed frame -/

/-- **The frame pushed along an arrow of `𝒯`.** -/
def framePush (f : SMor) (V : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ :=
  mmV f.m (shV (f.N - f.n) V) (ctV f.α) + mmV f.N (eW f.n f.N) (ctV f.φ)

section Push

variable (f : SMor) (hf : f.β = idV f.n) {R : ℕ} {V : ℕ → ℕ → ℂ} (hV : RS R f.m V)
  (hiso : mmV R (ctV V) V = idV f.m)

include hf in
theorem telArr_nN : f.n ≤ f.N := telArr_n_le f hf

include hf in
theorem phi_low : ∀ k p, p < f.n → f.φ k p = 0 := fun k p hp => by
  have e := congrFun (congrFun f.e6 k) p
  rw [hf] at e
  simp only [mmV, idV, Pi.zero_apply, mul_ite, mul_one, mul_zero] at e
  rw [Finset.sum_eq_single p] at e
  · simpa [hp] using e
  · intro b _ hb; rw [ite_eq_right]; intro h; exact hb h.1
  · intro h; exact absurd (Finset.mem_range.2 (lt_of_lt_of_le hp (telArr_nN f hf))) h

include hf in
theorem idV_ctphi : mmV f.N (idV f.n) (ctV f.φ) = 0 := by
  funext k l
  simp only [mmV, idV, ctV, Pi.zero_apply, ite_mul, one_mul, zero_mul]
  refine Finset.sum_eq_zero fun q _ => ?_
  split_ifs with h
  · rw [phi_low f hf l q (h.1 ▸ h.2), star_zero]
  · rfl

theorem mmV_sub_left (N : ℕ) (A B C : ℕ → ℕ → ℂ) : mmV N (A - B) C = mmV N A C - mmV N B C := by
  funext i j; simp only [mmV, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem rows_ctV {r c : ℕ} {A : ℕ → ℕ → ℂ} (h : RS r c A) : ∀ k l, c ≤ k → ctV A k l = 0 :=
  fun k l hk => rowS (RS_ctV h) k l hk

include hf in
/-- The new lines vanish on the old coordinates of `φ*`: `1_n φ*`-free form, `E φ*` only sees `[n, N)`. -/
theorem idV_ctE : mmV f.N (idV f.n) (ctV (eW f.n f.N)) = 0 := by
  funext k l
  simp only [mmV, idV, ctV, star_eW, Pi.zero_apply, ite_mul, one_mul, zero_mul]
  refine Finset.sum_eq_zero fun q _ => ?_
  split_ifs with h
  · simp only [eW]; rw [ite_eq_right (by omega)]
  · rfl

include hf hV hiso in
/-- **The pushed frame is an isometry.** -/
theorem framePush_iso : mmV (f.N - f.n + R) (ctV (framePush f V)) (framePush f V) = idV f.M := by
  have hc : f.N - f.n = f.N - f.n := rfl
  set c := f.N - f.n
  set S' := shV c V
  set E := eW f.n f.N
  have hct : ctV (framePush f V) = mmV f.m f.α (ctV S') + mmV f.N f.φ (ctV E) := by
    simp only [framePush, ctV_add, ctV_mmV, ctV_ctV]; rfl
  have t1 : mmV (c + R) (mmV f.m f.α (ctV S')) (mmV f.m S' (ctV f.α)) = mmV f.m f.α (ctV f.α) := by
    rw [mmV_assoc, ← mmV_assoc f.m (c + R), mmV_shV, hiso, mmV_idV_left (rows_ctV f.sα) le_rfl]
  have t2 : mmV (c + R) (mmV f.m f.α (ctV S')) (mmV f.N E (ctV f.φ)) = 0 := by
    rw [mmV_assoc, ← mmV_assoc f.N (c + R), mmV_shV_eW _ c _ _ rfl, mmV_zero_left, mmV_zero_right]
  have t3 : mmV (c + R) (mmV f.N f.φ (ctV E)) (mmV f.m S' (ctV f.α)) = 0 := by
    rw [mmV_assoc, ← mmV_assoc f.m (c + R), mmV_eW_shV _ c _ _ rfl, mmV_zero_left, mmV_zero_right]
  have hE : mmV (c + R) (ctV E) E = idV f.N - idV f.n :=
    eq_sub_of_add_eq (eW_ct_eW (telArr_nN f hf) (Nat.le_add_right _ _))
  have t4 : mmV (c + R) (mmV f.N f.φ (ctV E)) (mmV f.N E (ctV f.φ)) = mmV f.N f.φ (ctV f.φ) := by
    rw [mmV_assoc, ← mmV_assoc f.N (c + R), hE, mmV_sub_left, idV_ctphi f hf, sub_zero,
      mmV_idV_left (rows_ctV f.sφ) le_rfl]
  rw [hct]
  change mmV (c + R) _ (mmV f.m S' (ctV f.α) + mmV f.N E (ctV f.φ)) = _
  rw [mmV_add_left, mmV_add_right, mmV_add_right, t1, t2, t3, t4, add_zero, zero_add, add_comm]
  exact f.e4

include hf hV in
/-- **The range projection of the pushed frame is the stabilized range projection.** -/
theorem framePush_proj :
    mmV f.M (framePush f V) (ctV (framePush f V)) = preP (f.N - f.n) (mmV f.m V (ctV V)) := by
  set c := f.N - f.n
  set S' := shV c V
  set E := eW f.n f.N
  have hct : ctV (framePush f V) = mmV f.m f.α (ctV S') + mmV f.N f.φ (ctV E) := by
    simp only [framePush, ctV_add, ctV_mmV, ctV_ctV]; rfl
  have hS' : RS (c + R) f.m S' := RS_shV hV
  have t1 : mmV f.M (mmV f.m S' (ctV f.α)) (mmV f.m f.α (ctV S')) = mmV f.m S' (ctV S') := by
    rw [mmV_assoc, ← mmV_assoc f.m f.M, f.e1, mmV_idV_left (rows_ctV hS') le_rfl]
  have h5' : mmV f.M (ctV f.φ) f.α = 0 := by
    have := congrArg ctV f.e5; rwa [ctV_mmV, ctV_ctV, ctV_zero] at this
  have t2 : mmV f.M (mmV f.m S' (ctV f.α)) (mmV f.N f.φ (ctV E)) = 0 := by
    rw [mmV_assoc, ← mmV_assoc f.N f.M, f.e5, mmV_zero_left, mmV_zero_right]
  have t3 : mmV f.M (mmV f.N E (ctV f.φ)) (mmV f.m f.α (ctV S')) = 0 := by
    rw [mmV_assoc, ← mmV_assoc f.m f.M, h5', mmV_zero_left, mmV_zero_right]
  have h3 : mmV f.M (ctV f.φ) f.φ = idV f.N - idV f.n := by
    have e := f.e3
    rw [hf, ctV_idV, mmV_idV_left (rowS (RS_idV _)) le_rfl] at e
    exact eq_sub_of_add_eq e
  have t4 : mmV f.M (mmV f.N E (ctV f.φ)) (mmV f.N f.φ (ctV E)) = idV c := by
    rw [mmV_assoc, ← mmV_assoc f.N f.M, h3, mmV_sub_left, idV_ctE f hf, sub_zero,
      mmV_idV_left (rows_ctV (RS_eW f.n f.N)) le_rfl]
    exact eW_eW_ct (telArr_nN f hf)
  rw [hct]
  change mmV f.M (mmV f.m S' (ctV f.α) + mmV f.N E (ctV f.φ)) _ = _
  rw [mmV_add_left, mmV_add_right, mmV_add_right, t1, t2, t3, t4, add_zero, zero_add]
  exact shV_proj c f.m V

end Push

/-- **Identities push trivially.** -/
theorem framePush_sId (a : ℕ × ℕ) {R : ℕ} {V : ℕ → ℕ → ℂ} (hV : RS R a.1 V) : framePush (sId a) V = V := by
  change mmV a.1 (shV (a.2 - a.2) V) (ctV (idV a.1)) + mmV a.2 (eW a.2 a.2) (ctV 0) = V
  rw [Nat.sub_self, shV_zero, ctV_idV, ctV_zero, mmV_zero_right, add_zero,
    mmV_idV_right (colS hV) le_rfl]

/-- New lines of a composite, on the old coordinates. -/
theorem eW_ctphi (n N N' : ℕ) (hn : n ≤ N) (hN : N ≤ N') (Y : ℕ → ℕ → ℂ) (hY : ∀ k l, N ≤ k → Y k l = 0) :
    mmV N' (eW n N') Y = mmV N (shV (N' - N) (eW n N)) Y := by
  rw [← mmV_size_le' (A := eW n N') hN hY]
  funext i l
  simp only [mmV]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.mem_range.1 hp
  simp only [eW, shV]
  by_cases h : n ≤ p ∧ p < N' ∧ i + p + 1 = N'
  · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left ⟨h.1, hp', by omega⟩]
  · rw [ite_eq_right h]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)

/-- New lines of a composite, on the new coordinates. -/
theorem eW_ctphi' (n n' N : ℕ) (hn : n ≤ n') (Y : ℕ → ℕ → ℂ) (hY : ∀ k l, k < n' → Y k l = 0) :
    mmV N (eW n N) Y = mmV N (eW n' N) Y := by
  funext i l
  simp only [mmV]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p < n'
  · rw [hY p l hp, mul_zero, mul_zero]
  · simp only [eW]
    congr 1
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **Pushing frames is functorial along the composition of `𝒯`.** -/
theorem framePush_comp (f g : SMor) (h : (f.M, f.N) = (g.m, g.n)) (hf : f.β = idV f.n) (hg : g.β = idV g.n)
    (V : ℕ → ℕ → ℂ) : framePush (sComp f g h) V = framePush g (framePush f V) := by
  have hM : f.M = g.m := congrArg Prod.fst h
  have hN : f.N = g.n := congrArg Prod.snd h
  have h1 := telArr_nN f hf
  have h2 := telArr_nN g hg
  have hc : (sComp f g h).N - (sComp f g h).n = (f.N - f.n) + (g.N - g.n) := by
    change g.N - f.n = _; omega
  -- the left side
  have hphi : ctV (sComp f g h).φ = mmV g.m (ctV f.φ) (ctV g.α) + ctV g.φ := by
    change ctV (mmV g.n (mmV g.m g.α f.φ) (ctV g.β) + g.φ) = _
    rw [ctV_add, ctV_mmV, ctV_ctV, ctV_mmV, hg,
      mmV_idV_left (rowsMM _ (fun k l hk => rows_ctV f.sφ k l (by omega))) le_rfl]
  have hal : ctV (sComp f g h).α = mmV g.m (ctV f.α) (ctV g.α) := ctV_mmV _ _ _
  unfold framePush
  rw [hc, hal, hphi]
  change mmV f.m (shV (f.N - f.n + (g.N - g.n)) V) (mmV g.m (ctV f.α) (ctV g.α)) +
      mmV g.N (eW f.n g.N) (mmV g.m (ctV f.φ) (ctV g.α) + ctV g.φ) = _
  rw [mmV_add_right, ← mmV_assoc g.m f.m, ← mmV_assoc g.m g.N,
    eW_ctphi f.n f.N g.N h1 (by omega) _ (fun k l hk => rows_ctV f.sφ k l hk),
    eW_ctphi' f.n g.n g.N (by omega) _ (fun k l hk => by simp only [ctV]; rw [phi_low g hg l k hk, star_zero]),
    shV_add, shV_mmV, shV_mmV, shV_shV, ← hN, mmV_add_left, add_assoc]

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
