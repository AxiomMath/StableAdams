module

public import StableAdams.Algebra.Homology.SpectralSequence.FilteredComplex
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.FiltrationDescent
import StableAdams.Algebra.Homology.SpectralSequence.FilteredComplexConvergence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The transgression comparison with second-page fibre gaps

The transgression comparison for a filtered chain map `Φ : C ⟶ D` of first-quadrant filtered
complexes, in which each intermediate position may vanish either on the first page `E¹` or on the
second page `E²`.

* `exists_descend_two`: if `E²_{a,m} = 0`, every `w ∈ F_a C_m` with `dw ∈ F_{a-2}` is `w' + dz`
  with `w' ∈ F_{a-1}` and `z ∈ F_{a+1}`;
* `exists_descend_mixed`: iterated descent through positions where `E¹` or (when the boundary
  lies low enough) `E²` vanishes;
* **`FH_zero_eq_bot_of_comparison'`**: for `n ≥ 1`, suppose
  "`E¹_{a,n}(C) = 0` or `E²_{a,n}(C) = 0`" (`1 ≤ a ≤ n - 1`) and
  "`E¹_{a,n+1}(D) = 0` or `E²_{a,n+1}(D) = 0`" (`2 ≤ a ≤ n`), that `Φ` is injective on `E²_{0,n}`
  and surjective on `E²_{n+1,n+1}`, and that `F_0 H_n(D) = 0`. Then `F_0 H_n(C) = 0`.

These are the gaps available when the fibre has homology in more than one low degree but the base
is simply connected (`E²_{1,b} = H_1(B; H_b F) = 0`).
-/

universe u

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence

open StableAdams.ArithmeticFractureSquare.FilteredSpectral

variable {R : Type u} [Ring R] {C D : ChainComplex (ModuleCat.{u} R) ℕ}

section DescendTwo

variable {Fl : Filtration C}

/-- A vanishing second page lets a chain whose boundary lies two steps lower descend one step. -/
lemma exists_descend_two {a : ℤ} {m : ℕ} (hE : ∀ e : E Fl 1 a m, e = 0) {w : C.X m}
    (hw : w ∈ Fl.F a m) (hdw : dO C m w ∈ Fl.F (a - 2) (m - 1)) :
    ∃ w' ∈ Fl.F (a - 1) m, ∃ z ∈ Fl.F (a + 1) (m + 1), w = w' + dI C m z := by
  have hZ : w ∈ Zr Fl (1 + 1) a m := ⟨hw, Fl.F_congr (by push_cast; ring) hdw⟩
  have h0 := hE (mkE Fl w hZ)
  rw [mkE_eq_zero] at h0
  obtain ⟨y, hy, t, ht, hyt⟩ := Submodule.mem_sup.mp h0
  obtain ⟨z, hz, rfl⟩ := ht
  exact ⟨y, hy.1, z, Fl.F_congr (by push_cast; ring) hz.1, hyt.symm⟩

/-- **Mixed descent.** -/
theorem exists_descend_mixed {m : ℕ} (lo lo' : ℤ) (hlo : lo' ≤ lo) :
    ∀ (k : ℕ) (_ : ∀ a : ℤ, lo < a → a ≤ lo + k →
        (∀ e : E Fl 0 a m, e = 0) ∨ (lo' ≤ a - 2 ∧ ∀ e : E Fl 1 a m, e = 0)) (w : C.X m),
      w ∈ Fl.F (lo + k) m → dO C m w ∈ Fl.F lo' (m - 1) →
        ∃ w' ∈ Fl.F lo m, ∃ z ∈ Fl.F (lo + k + 1) (m + 1), w = w' + dI C m z := by
  intro k
  induction k with
  | zero =>
    intro _ w hw _
    exact ⟨w, by simpa using hw, 0, zero_mem _, by simp⟩
  | succ k ih =>
    intro hE w hw hdw
    have step : ∃ w₁ ∈ Fl.F (lo + (k + 1 : ℕ) - 1) m,
        ∃ z₁ ∈ Fl.F (lo + (k + 1 : ℕ) + 1) (m + 1), w = w₁ + dI C m z₁ := by
      rcases hE (lo + (k + 1 : ℕ)) (by push_cast; omega) le_rfl with h1 | ⟨hlo2, h2⟩
      · obtain ⟨w₁, hw₁, z₁, hz₁, e⟩ := exists_descend_one (a := lo + (k + 1 : ℕ)) h1 hw
          (Fl.mono (by push_cast; omega) _ hdw)
        exact ⟨w₁, hw₁, z₁, Fl.mono (by omega) _ hz₁, e⟩
      · exact exists_descend_two h2 hw (Fl.mono hlo2 _ hdw)
    obtain ⟨w₁, hw₁, z₁, hz₁, rfl⟩ := step
    have hd : dO C m w₁ = dO C m (w₁ + dI C m z₁) := by
      rw [map_add, dO_dI, add_zero]
    obtain ⟨w', hw', z₂, hz₂, h⟩ := ih (fun a h1 h2 => hE a h1 (by push_cast at h2 ⊢; omega)) w₁
      (Fl.F_congr (by push_cast; ring) hw₁) (hd ▸ hdw)
    refine ⟨w', hw', z₂ + z₁, add_mem (Fl.mono (by push_cast; omega) _ hz₂)
      (Fl.F_congr (by push_cast; ring) hz₁), ?_⟩
    rw [h, map_add, add_assoc]

end DescendTwo

section Comparison

variable {Fl : Filtration C} {Gl : Filtration D}

lemma dI_dI' (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) (x : C.X (n + 1 + 1)) :
    dI C n (dI C (n + 1) x) = 0 :=
  dO_dI C (n + 1) x

lemma hcls_eq_zero_iff' {n : ℕ} (x : C.X n) (hx : dO C n x = 0) :
    hcls x hx = 0 ↔ ∃ y, dI C n y = x := by
  unfold hcls
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, hy⟩

lemma mem_FH_iff' {a : ℤ} {n : ℕ} (h : Hc C n) :
    h ∈ FH Fl a n ↔ ∃ (x : C.X n) (hx : dO C n x = 0), x ∈ Fl.F a n ∧ hcls x hx = h := by
  constructor
  · rintro ⟨⟨x, hx⟩, hxF, rfl⟩
    exact ⟨x, hx, hxF, rfl⟩
  · rintro ⟨x, hx, hxF, rfl⟩
    exact mem_FH x hx hxF

lemma mem_zero_of_neg' (hF : FirstQuadrant Fl) {a : ℤ} (ha : a < 0) {m : ℕ} {x : C.X m}
    (hx : x ∈ Fl.F a m) : x = 0 := by
  rw [hF.neg a ha m] at hx
  exact (Submodule.mem_bot R).mp hx

/-- `E²`-injectivity at `(0, n)` upgrades to `E^{n+1}` when the target has the fibre gap. -/
theorem bd_zero_of_bd_succ' (hG : FirstQuadrant Gl) (n : ℕ)
    (hEG : ∀ a : ℤ, 2 ≤ a → a ≤ n →
      (∀ e : E Gl 0 a (n + 1), e = 0) ∨ (∀ e : E Gl 1 a (n + 1), e = 0)) {y : D.X n}
    (hy : y ∈ Bd Gl n 0 n) : y ∈ Bd Gl 1 0 n := by
  obtain ⟨y₁, hy₁, t, ht, hyt⟩ := Submodule.mem_sup.mp hy
  obtain ⟨w, hw, rfl⟩ := ht
  have hy₁0 : y₁ = 0 := mem_zero_of_neg' hG (by omega) hy₁.1
  subst hy₁0
  rw [zero_add] at hyt
  subst hyt
  rcases Nat.lt_or_ge n 1 with hn | hn
  · obtain rfl : n = 0 := by omega
    refine Submodule.mem_sup_right ⟨w, ⟨?_, ?_⟩, rfl⟩
    · exact Gl.mono (a := (0 : ℤ) + ((0 : ℕ) : ℤ)) (b := (0 : ℤ) + ((1 : ℕ) : ℤ)) (by norm_num)
        _ hw.1
    · exact Gl.F_congr (by omega) hw.2
  · have hw2 : w ∈ Gl.F ((1 : ℤ) + (n - 1 : ℕ)) (n + 1) :=
      Gl.F_congr (by omega) hw.1
    have h2 : dO D (n + 1) w ∈ Gl.F 0 (n + 1 - 1) := Gl.F_congr (by omega) hw.2
    have hdw : dO D (n + 1) w ∈ Gl.F 1 (n + 1 - 1) :=
      Gl.mono (a := 0) (b := 1) (by norm_num) _ h2
    obtain ⟨w', hw', z, -, hwz⟩ := exists_descend_mixed (Fl := Gl) (m := n + 1) 1 0 (by norm_num)
      (n - 1) (fun a h1 h2 => (hEG a (by omega) (by omega)).imp id fun h => ⟨by omega, h⟩) w hw2
      (Gl.F_congr (by omega) h2)
    refine Submodule.mem_sup_right ⟨w', ⟨Gl.F_congr (by omega) hw', ?_⟩, ?_⟩
    · have : dI D n w' = dI D n w := by
        rw [hwz, map_add, dI_dI', add_zero]
      rw [SetLike.mem_coe, Submodule.mem_comap]
      change dI D n w' ∈ _
      rw [this]
      exact Gl.F_congr (by omega) h2
    · change dI D n w' = dI D n w
      rw [hwz, map_add, dI_dI', add_zero]

/-- **The transgression comparison.** -/
theorem FH_zero_eq_bot_of_comparison' (Φ : FilteredHom Fl Gl) (hF : FirstQuadrant Fl)
    (hG : FirstQuadrant Gl) (n : ℕ) (hn : 1 ≤ n)
    (hEF : ∀ a : ℤ, 1 ≤ a → a ≤ (n : ℤ) - 1 →
      (∀ e : E Fl 0 a n, e = 0) ∨ (∀ e : E Fl 1 a n, e = 0))
    (hEG : ∀ a : ℤ, 2 ≤ a → a ≤ n →
      (∀ e : E Gl 0 a (n + 1), e = 0) ∨ (∀ e : E Gl 1 a (n + 1), e = 0))
    (inj1 : Function.Injective (Φ.Emap 1 0 n))
    (surj1 : Function.Surjective (Φ.Emap 1 ((n + 1 : ℕ) : ℤ) (n + 1)))
    (hGH : FH Gl 0 n = ⊥) : FH Fl 0 n = ⊥ := by
  rw [eq_bot_iff]
  intro h hh
  obtain ⟨c, hc, hcF, rfl⟩ := (mem_FH_iff' h).1 hh
  rw [Submodule.mem_bot]
  -- `Φ c` bounds in `D`
  have hΦc : dO D n ((Φ.φ.f n).hom c) = 0 := Φ.map_cycle hc
  have hΦc0 : hcls _ hΦc = 0 := by
    have := mem_FH (Fl := Gl) _ hΦc (Φ.mem 0 n c hcF)
    rw [hGH] at this
    exact (Submodule.mem_bot R).mp this
  obtain ⟨β, hβ⟩ := (hcls_eq_zero_iff' _ _).1 hΦc0
  -- `β` survives to page `n + 1` at `(n + 1, n + 1)`
  have hβZ : β ∈ Zr Gl (1 + 1) ((n + 1 : ℕ) : ℤ) (n + 1) := by
    refine ⟨by rw [hG.F_top le_rfl]; trivial, ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change dI D n β ∈ _
    rw [hβ]
    exact Gl.mono (by push_cast; omega) _ (Φ.mem 0 n c hcF)
  obtain ⟨e, he⟩ := surj1 (mkE Gl β hβZ)
  obtain ⟨b₁, hb₁, rfl⟩ := mkE_surjective Fl e
  rw [FilteredHom.Emap_mkE, mkE_eq_iff] at he
  -- push `d b₁` down to `F_0`
  have hdb₁ : dO C (n + 1) b₁ ∈ Fl.F ((0 : ℤ) + (n - 1 : ℕ)) n := by
    have := hb₁.2
    rw [SetLike.mem_coe, Submodule.mem_comap] at this
    exact Fl.F_congr (by push_cast; omega) this
  have hddb₁ : dO C n (dO C (n + 1) b₁) ∈ Fl.F 0 (n - 1) := by
    have := dO_dI C n b₁
    change dO C n (dI C n b₁) ∈ _
    rw [this]
    exact zero_mem _
  have hddb₁' : dO C n (dO C (n + 1) b₁) ∈ Fl.F (-1) (n - 1) := by
    have := dO_dI C n b₁
    change dO C n (dI C n b₁) ∈ _
    rw [this]
    exact zero_mem _
  obtain ⟨x', hx', z, hz, hxz⟩ := exists_descend_mixed (Fl := Fl) (m := n) 0 (-1) (by norm_num)
    (n - 1) (fun a h1 h2 => (hEF a (by omega) (by omega)).imp id fun h => ⟨by omega, h⟩) _
    hdb₁ hddb₁'
  clear hddb₁
  set b := b₁ - z with hb
  have hdb : dI C n b = x' := by
    rw [hb, map_sub]
    change dI C n b₁ = _ at hxz
    rw [hxz]
    abel
  -- the comparison in `D`
  obtain ⟨y₁, hy₁, t, ht, hyt⟩ := Submodule.mem_sup.mp he
  obtain ⟨x₂, -, rfl⟩ := ht
  -- `Φ(db) - Φ c ∈ Bd Gl n 0 n`
  have hkey : (Φ.φ.f n).hom (x' - c) ∈ Bd Gl n 0 n := by
    refine Submodule.mem_sup_right ⟨y₁ - (Φ.φ.f (n + 1)).hom z, ⟨?_, ?_⟩, ?_⟩
    · refine sub_mem (Gl.F_congr (by push_cast; ring) hy₁.1) (Φ.mem _ _ z (Fl.mono ?_ _ hz))
      omega
    · rw [SetLike.mem_coe, Submodule.mem_comap]
      have hd : dI D n (y₁ - (Φ.φ.f (n + 1)).hom z) = (Φ.φ.f n).hom (x' - c) := by
        have e1 : y₁ = (Φ.φ.f (n + 1)).hom b₁ - β - dI D (n + 1) x₂ := by rw [← hyt]; abel
        rw [e1]
        rw [map_sub, map_sub, map_sub, dI_dI', sub_zero, hβ]
        have h1 : dI D n ((Φ.φ.f (n + 1)).hom b₁) = (Φ.φ.f n).hom (dI C n b₁) :=
          chain_comm_apply Φ.φ (n + 1) n b₁
        have h2 : dI D n ((Φ.φ.f (n + 1)).hom z) = (Φ.φ.f n).hom (dI C n z) :=
          chain_comm_apply Φ.φ (n + 1) n z
        rw [h1, h2, ← hdb, hb]
        simp only [map_sub]
        abel
      change dI D n _ ∈ _
      rw [hd]
      exact Gl.F_congr (by omega) (Φ.mem 0 n _ (sub_mem hx' hcF))
    · change dI D n _ = _
      rw [map_sub, ← hdb]
      have e1 : y₁ = (Φ.φ.f (n + 1)).hom b₁ - β - dI D (n + 1) x₂ := by rw [← hyt]; abel
      rw [e1, map_sub, map_sub, dI_dI', sub_zero, hβ]
      have h1 : dI D n ((Φ.φ.f (n + 1)).hom b₁) = (Φ.φ.f n).hom (dI C n b₁) :=
        chain_comm_apply Φ.φ (n + 1) n b₁
      have h2 : dI D n ((Φ.φ.f (n + 1)).hom z) = (Φ.φ.f n).hom (dI C n z) :=
        chain_comm_apply Φ.φ (n + 1) n z
      rw [h1, h2, hb, map_sub, map_sub, map_sub]
      abel
  -- injectivity at `(0, n)`
  have hxc : x' - c ∈ Zr Fl (1 + 1) 0 n := by
    refine ⟨sub_mem hx' hcF, ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, hc, sub_zero, ← hdb]
    change dO C n (dI C n b) ∈ _
    rw [dO_dI]
    exact zero_mem _
  have hinj : mkE Fl (x' - c) hxc = 0 := by
    apply inj1
    rw [map_zero, FilteredHom.Emap_mkE, mkE_eq_zero]
    exact bd_zero_of_bd_succ' hG n hEG hkey
  rw [mkE_eq_zero] at hinj
  obtain ⟨y, hy, t, ht, hyt⟩ := Submodule.mem_sup.mp hinj
  obtain ⟨w, -, rfl⟩ := ht
  have hy0 : y = 0 := mem_zero_of_neg' hF (by omega) hy.1
  subst hy0
  rw [zero_add] at hyt
  refine (hcls_eq_zero_iff' c hc).2 ⟨b - w, ?_⟩
  rw [map_sub, hdb, hyt]
  abel

end Comparison

end StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
