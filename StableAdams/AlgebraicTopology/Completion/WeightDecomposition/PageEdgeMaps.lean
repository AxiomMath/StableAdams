module

public import StableAdams.Algebra.Homology.SpectralSequence.FilteredComplex
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Edge maps between consecutive pages

For a filtered complex and positions where the incoming, resp. outgoing, differentials vanish
identically, consecutive pages are related by representative-preserving maps:

* `botMap` (needs `Bd^{r+2} ≤ Bd^{r+1}`, e.g. at `a = n` for `r ≥ 1`): `E^{r+2}_{a,n} → E^{r+1}_{a,n}`,
  injective (`botMap_injective`) with image the kernel of `d^{r+1}` (`exists_lift_of_dr`);
* `leftMap` (at `a = 0`): `E^{r+1}_{0,n} → E^{r+2}_{0,n}`, surjective (`leftMap_surjective`).

Both intertwine the maps induced by a filtered endomorphism.
-/

open CategoryTheory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS

open StableAdams.ArithmeticFractureSquare.FilteredSpectral

variable {R : Type u} [Field R] {C : ChainComplex (ModuleCat.{u} R) ℕ} {Fl : Filtration C}
  (Φ : FilteredHom Fl Fl)

/-! ### The bottom row -/

section Bottom

variable (r : ℕ) (a : ℤ) (n : ℕ) (hBd : Bd Fl (r + 1) a n ≤ Bd Fl r a n)

/-- `E^{r+2}_{a,n} → E^{r+1}_{a,n}`, the identity on representatives. -/
def botMap : E Fl (r + 1) a n →ₗ[R] E Fl r a n :=
  Submodule.mapQ _ _ (Submodule.inclusion (Zr_anti Fl (by omega) a n)) fun z hz => hBd hz

lemma botMap_mkE (x : C.X n) (hx : x ∈ Zr Fl (r + 1 + 1) a n) :
    botMap r a n hBd (mkE Fl x hx) = mkE Fl x (Zr_anti Fl (by omega) a n hx) := rfl

lemma mem_Bd_succ_of_mem_Bd {x : C.X n} (hx : x ∈ Zr Fl (r + 1 + 1) a n)
    (hb : x ∈ Bd Fl r a n) : x ∈ Bd Fl (r + 1) a n := by
  obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp hb
  obtain ⟨y, hy, rfl⟩ := hw
  refine Submodule.mem_sup.mpr ⟨z, ⟨hz.1, ?_⟩, dI C n y, ⟨y, ⟨Fl.mono (by omega) _ hy.1, ?_⟩, rfl⟩,
    hzw⟩
  · rw [SetLike.mem_coe, Submodule.mem_comap]
    have hz' : z = x - dI C n y := by rw [← hzw]; abel
    rw [hz', map_sub]
    have h0 : dO C n (dI C n y) = 0 := by
      rcases n with _ | n
      · exact dO_zero C _
      · exact dO_dI C (n + 1) y
    rw [h0, sub_zero]
    exact Fl.F_congr (by push_cast; ring) hx.2
  · have := hy.2
    exact Fl.F_congr (by push_cast; ring) this

lemma botMap_injective : Function.Injective (botMap r a n hBd) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro e he
  obtain ⟨x, hx, rfl⟩ := mkE_surjective _ e
  rw [botMap_mkE, mkE_eq_zero] at he
  rw [mkE_eq_zero]
  exact mem_Bd_succ_of_mem_Bd r a n hx he

lemma botMap_intertwine (e : E Fl (r + 1) a n) :
    botMap r a n hBd (Φ.Emap (r + 1) a n e) = Φ.Emap r a n (botMap r a n hBd e) := by
  obtain ⟨x, hx, rfl⟩ := mkE_surjective _ e
  rfl

omit hBd in
/-- Classes killed by `d^{r+1}` lift to the next page. -/
lemma exists_lift_of_dr (n : ℕ) (e : E Fl r a (n + 1)) (he : dr Fl r a (n + 1) e = 0) :
    ∃ x : C.X (n + 1), ∃ hx : x ∈ Zr Fl (r + 1 + 1) a (n + 1),
      mkE Fl x (Zr_anti Fl (by omega) a (n + 1) hx) = e := by
  obtain ⟨x, hx, rfl⟩ := mkE_surjective _ e
  rw [dr_mkE, mkE_eq_zero] at he
  obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp he
  obtain ⟨y₀, hy, rfl⟩ := hw
  let y : C.X (n + 1) := y₀
  have hy' : y ∈ Zr Fl r (a - 1) (n + 1) := ⟨Fl.F_congr (by ring) hy.1, Fl.F_congr (by ring) hy.2⟩
  refine ⟨x - y, ⟨sub_mem hx.1 (Fl.mono (by omega) _ hy'.1), ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, Submodule.mem_comap, map_sub]
    have e : dO C (n + 1) y = dI C (n + 1 - 1) y₀ := rfl
    rw [e, ← hzw, add_sub_cancel_right]
    exact Fl.F_congr (by push_cast; ring) hz.1
  · rw [← sub_eq_zero, mkE_sub, mkE_eq_zero]
    have : x - y - x = -y := by abel
    rw [this]
    exact neg_mem (Zr_le_Bd Fl hy')

end Bottom

/-- The hypothesis of `botMap` above the diagonal `n + 1 ≤ a + r`. -/
lemma Bd_succ_le_of_top (hF : FirstQuadrant Fl) (r : ℕ) (a : ℤ) (n : ℕ)
    (h : ((n + 1 : ℕ) : ℤ) ≤ a + r) : Bd Fl (r + 1) a n ≤ Bd Fl r a n := by
  refine sup_le (fun x hx => Zr_le_Bd Fl (Zr_anti Fl (by omega) _ n hx)) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine Submodule.mem_sup_right ⟨y, ⟨?_, Fl.F_congr (by push_cast; ring) hy.2⟩, rfl⟩
  rw [hF.F_top h]
  exact Submodule.mem_top

/-! ### The left column -/

section Left

variable (hF : FirstQuadrant Fl) (r : ℕ) (n : ℕ)

include hF in
lemma Zr_zero_le : Zr Fl (r + 1) 0 n ≤ Zr Fl (r + 1 + 1) 0 n := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  have h := hx.2
  rw [SetLike.mem_coe, Submodule.mem_comap, hF.neg _ (by omega)] at h
  rw [SetLike.mem_coe, Submodule.mem_comap, hF.neg _ (by omega)]
  exact h

include hF in
lemma Bd_zero_le : Bd Fl r 0 n ≤ Bd Fl (r + 1) 0 n := by
  refine sup_le (fun x hx => ?_) ?_
  · have h : x = 0 := by
      have h1 := hx.1
      rw [hF.neg _ (by omega)] at h1
      exact (Submodule.mem_bot R).mp h1
    rw [h]
    exact zero_mem _
  · rintro _ ⟨y, hy, rfl⟩
    exact Submodule.mem_sup_right ⟨y, ⟨Fl.mono (by omega) _ hy.1, Fl.F_congr (by push_cast; ring) hy.2⟩,
      rfl⟩

/-- `E^{r+1}_{0,n} → E^{r+2}_{0,n}`, the identity on representatives. -/
def leftMap : E Fl r 0 n →ₗ[R] E Fl (r + 1) 0 n :=
  Submodule.mapQ _ _ (Submodule.inclusion (Zr_zero_le hF r n)) fun _ hz => Bd_zero_le hF r n hz

lemma leftMap_surjective : Function.Surjective (leftMap hF r n) := by
  intro e
  obtain ⟨x, hx, rfl⟩ := mkE_surjective _ e
  exact ⟨mkE Fl x (Zr_anti Fl (by omega) 0 n hx), rfl⟩

lemma leftMap_intertwine (e : E Fl r 0 n) :
    leftMap hF r n (Φ.Emap r 0 n e) = Φ.Emap (r + 1) 0 n (leftMap hF r n e) := by
  obtain ⟨x, hx, rfl⟩ := mkE_surjective _ e
  rfl

end Left

end StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS
