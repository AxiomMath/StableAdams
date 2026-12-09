module

public import StableAdams.Algebra.Homology.ModuleCat.FieldDuality
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

@[expose] public section

/-!
# The spectral sequence of a filtered chain complex (representative quotients)

`C` is a nonnegative chain complex of `R`-modules with an increasing filtration `F a ⊆ C` by
subcomplexes. With total degree `n` (so `b = n - a`),
`Zʳ_{a,n} = {x ∈ F_a C_n | dx ∈ F_{a-r} C_{n-1}}` and the page `r + 1` is
`E^{r+1}_{a,n} = Z^{r+1}_{a,n} / (Zʳ_{a-1,n} + d Zʳ_{a+r,n+1})`.
The differential `[x] ↦ [dx]` goes to `(a - (r+1), n - 1)`, squares to zero, and the next page
is its homology.
-/

open CategoryTheory

universe u

namespace StableAdams.ArithmeticFractureSquare.FilteredSpectral

open FieldDuality

variable {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)

/-- `dₙ : Cₙ → Cₙ₋₁`. -/
abbrev dO (n : ℕ) : C.X n →ₗ[R] C.X (n - 1) := (C.d n (n - 1)).hom

/-- `dₙ₊₁ : Cₙ₊₁ → Cₙ`. -/
abbrev dI (n : ℕ) : C.X (n + 1) →ₗ[R] C.X n := (C.d (n + 1) n).hom

theorem dO_dI (n : ℕ) (x : C.X (n + 1)) : dO C n (dI C n x) = 0 := by
  have h := congrArg (fun φ => ModuleCat.Hom.hom φ x) (C.d_comp_d (n + 1) n (n - 1))
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h
  exact h

theorem dO_zero (x : C.X 0) : dO C 0 x = 0 := by
  rw [dO, C.shape 0 (0 - 1) (by simp)]
  rfl

/-- An increasing filtration by subcomplexes. -/
structure Filtration where
  /-- `F_a C_n` -/
  F : ℤ → (n : ℕ) → Submodule R (C.X n)
  mono : ∀ {a b : ℤ}, a ≤ b → ∀ n, F a n ≤ F b n
  d_mem : ∀ a n x, x ∈ F a n → dO C n x ∈ F a (n - 1)

variable {C} (Fl : Filtration C)

theorem Filtration.dI_mem (a : ℤ) (n : ℕ) (x : C.X (n + 1)) (hx : x ∈ Fl.F a (n + 1)) :
    dI C n x ∈ Fl.F a n :=
  Fl.d_mem a (n + 1) x hx

/-- `Zʳ_{a,n} = {x ∈ F_a C_n | dx ∈ F_{a-r} C_{n-1}}`. -/
def Zr (r : ℕ) (a : ℤ) (n : ℕ) : Submodule R (C.X n) :=
  Fl.F a n ⊓ (Fl.F (a - r) (n - 1)).comap (dO C n)

theorem mem_Zr {r : ℕ} {a : ℤ} {n : ℕ} {x : C.X n} :
    x ∈ Zr Fl r a n ↔ x ∈ Fl.F a n ∧ dO C n x ∈ Fl.F (a - r) (n - 1) := Iff.rfl

theorem Filtration.F_congr {a b : ℤ} (h : a = b) {n : ℕ} {x : C.X n} (hx : x ∈ Fl.F a n) : x ∈ Fl.F b n :=
  h ▸ hx

theorem Zr_anti {r s : ℕ} (h : r ≤ s) (a : ℤ) (n : ℕ) : Zr Fl s a n ≤ Zr Fl r a n :=
  fun _ hx => ⟨hx.1, Fl.mono (by omega) _ hx.2⟩

/-- The denominator `Zʳ_{a-1,n} + d Zʳ_{a+r,n+1}` of page `r + 1`. -/
def Bd (r : ℕ) (a : ℤ) (n : ℕ) : Submodule R (C.X n) :=
  Zr Fl r (a - 1) n ⊔ (Zr Fl r (a + r) (n + 1)).map (dI C n)

/-- The page `E^{r+1}_{a,n}`. -/
abbrev E (r : ℕ) (a : ℤ) (n : ℕ) := SubQuot (Zr Fl (r + 1) a n) (Bd Fl r a n)

/-- Concrete homology `Hₙ(C) = ker dₙ / im dₙ₊₁`. -/
abbrev Hc (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :=
  SubQuot (LinearMap.ker (dO C n)) (LinearMap.range (dI C n))

/-- `F_aH_n(C)`: the image in `Hₙ(C)` of cycles lying in `F_a C_n`. -/
def FH (a : ℤ) (n : ℕ) : Submodule R (Hc C n) :=
  ((Fl.F a n).comap (LinearMap.ker (dO C n)).subtype).map
    ((LinearMap.range (dI C n)).comap (LinearMap.ker (dO C n)).subtype).mkQ

theorem dO_mem_Zr (r : ℕ) (a : ℤ) (n : ℕ) (x : C.X n) (hx : x ∈ Zr Fl (r + 1) a n) :
    dO C n x ∈ Zr Fl (r + 1) (a - (r + 1)) (n - 1) := by
  refine ⟨hx.2, ?_⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  rcases n with _ | n
  · have h : dO C (0 - 1) (dO C 0 x) = 0 := by rw [dO_zero]
    rw [h]
    exact zero_mem _
  · have h : dO C (n + 1 - 1) (dO C (n + 1) x) = 0 := dO_dI C n x
    rw [h]
    exact zero_mem _

theorem dI_mem_Zr (r : ℕ) (a : ℤ) (n : ℕ) (x : C.X (n + 1))
    (hx : x ∈ Zr Fl (r + 1) (a + (r + 1)) (n + 1)) : dI C n x ∈ Zr Fl (r + 1) a n := by
  refine ⟨Fl.F_congr (by push_cast; ring) hx.2, ?_⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, dO_dI]
  exact zero_mem _

/-- `d` restricted to `Z^{r+1}`, outgoing. -/
def dZ (r : ℕ) (a : ℤ) (n : ℕ) : Zr Fl (r + 1) a n →ₗ[R] Zr Fl (r + 1) (a - (r + 1)) (n - 1) :=
  (dO C n).restrict fun x hx => dO_mem_Zr Fl r a n x hx

/-- `d` restricted to `Z^{r+1}`, incoming into `(a, n)`. -/
def dZin (r : ℕ) (a : ℤ) (n : ℕ) : Zr Fl (r + 1) (a + (r + 1)) (n + 1) →ₗ[R] Zr Fl (r + 1) a n :=
  (dI C n).restrict fun x hx => dI_mem_Zr Fl r a n x hx

theorem dO_Bd (r : ℕ) (a : ℤ) (n : ℕ) (x : C.X n) (hx : x ∈ Bd Fl r a n) :
    dO C n x ∈ Bd Fl r (a - (r + 1)) (n - 1) := by
  rcases n with _ | n
  · rw [dO_zero]
    exact zero_mem _
  · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_right ⟨y, ?_, rfl⟩) ?_
    · exact ⟨Fl.F_congr (by ring) hy.1, Fl.F_congr (by ring) hy.2⟩
    · obtain ⟨w, -, rfl⟩ := hz
      have h : dO C (n + 1) (dI C (n + 1) w) = 0 := dO_dI C (n + 1) w
      rw [h]
      exact zero_mem _

theorem dI_Bd (r : ℕ) (a : ℤ) (n : ℕ) (x : C.X (n + 1)) (hx : x ∈ Bd Fl r (a + (r + 1)) (n + 1)) :
    dI C n x ∈ Bd Fl r a n := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ⟨y, ?_, rfl⟩) ?_
  · exact ⟨Fl.F_congr (by ring) hy.1, Fl.F_congr (by ring) hy.2⟩
  · obtain ⟨w, -, rfl⟩ := hz
    have h : dI C n (dI C (n + 1) w) = 0 := dO_dI C (n + 1) w
    rw [h]
    exact zero_mem _

/-- The page differential `d_{r+1} : E^{r+1}_{a,n} → E^{r+1}_{a-(r+1),n-1}`, `[x] ↦ [dx]`. -/
def dr (r : ℕ) (a : ℤ) (n : ℕ) : E Fl r a n →ₗ[R] E Fl r (a - (r + 1)) (n - 1) :=
  Submodule.mapQ _ _ (dZ Fl r a n) fun x hx => dO_Bd Fl r a n x hx

/-- The incoming page differential into `(a, n)`. -/
def drIn (r : ℕ) (a : ℤ) (n : ℕ) : E Fl r (a + (r + 1)) (n + 1) →ₗ[R] E Fl r a n :=
  Submodule.mapQ _ _ (dZin Fl r a n) fun x hx => dI_Bd Fl r a n x hx

theorem dr_drIn (r : ℕ) (a : ℤ) (n : ℕ) : dr Fl r a n ∘ₗ drIn Fl r a n = 0 := by
  ext ⟨x, hx⟩
  change Submodule.Quotient.mk (⟨dO C n (dI C n x), _⟩ : Zr Fl (r + 1) (a - (r + 1)) (n - 1)) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  change dO C n (dI C n x) ∈ Bd Fl r (a - (r + 1)) (n - 1)
  rw [dO_dI]
  exact zero_mem _

/-- The homology of page `r + 1` at `(a, n)`. -/
abbrev pageHomology (r : ℕ) (a : ℤ) (n : ℕ) :=
  SubQuot (LinearMap.ker (dr Fl r a n)) (LinearMap.range (drIn Fl r a n))

/-! ### Representatives -/

/-- The class of a representative. -/
def mkE {r : ℕ} {a : ℤ} {n : ℕ} (x : C.X n) (hx : x ∈ Zr Fl (r + 1) a n) : E Fl r a n :=
  Submodule.Quotient.mk ⟨x, hx⟩

theorem mkE_surjective {r : ℕ} {a : ℤ} {n : ℕ} (e : E Fl r a n) :
    ∃ x hx, mkE Fl (r := r) (a := a) (n := n) x hx = e := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ e
  exact ⟨x, hx, rfl⟩

theorem mkE_eq_zero {r : ℕ} {a : ℤ} {n : ℕ} (x : C.X n) (hx : x ∈ Zr Fl (r + 1) a n) :
    mkE Fl x hx = 0 ↔ x ∈ Bd Fl r a n :=
  Submodule.Quotient.mk_eq_zero _

theorem mkE_sub {r : ℕ} {a : ℤ} {n : ℕ} (x y : C.X n) (hx : x ∈ Zr Fl (r + 1) a n)
    (hy : y ∈ Zr Fl (r + 1) a n) :
    mkE Fl x hx - mkE Fl y hy = mkE Fl (x - y) (sub_mem hx hy) := rfl

theorem mkE_eq_iff {r : ℕ} {a : ℤ} {n : ℕ} (x y : C.X n) (hx : x ∈ Zr Fl (r + 1) a n)
    (hy : y ∈ Zr Fl (r + 1) a n) : mkE Fl x hx = mkE Fl y hy ↔ x - y ∈ Bd Fl r a n := by
  rw [← sub_eq_zero, mkE_sub, mkE_eq_zero]

theorem dr_mkE {r : ℕ} {a : ℤ} {n : ℕ} (x : C.X n) (hx : x ∈ Zr Fl (r + 1) a n) :
    dr Fl r a n (mkE Fl x hx) = mkE Fl (dO C n x) (dO_mem_Zr Fl r a n x hx) := rfl

theorem drIn_mkE {r : ℕ} {a : ℤ} {n : ℕ} (x : C.X (n + 1))
    (hx : x ∈ Zr Fl (r + 1) (a + (r + 1)) (n + 1)) :
    drIn Fl r a n (mkE Fl x hx) = mkE Fl (dI C n x) (dI_mem_Zr Fl r a n x hx) := rfl

theorem Zr_le_Bd {r : ℕ} {a : ℤ} {n : ℕ} : Zr Fl r (a - 1) n ≤ Bd Fl r a n := le_sup_left

/-! ### The next page is the homology of the differential -/

theorem mem_ker_dr {r : ℕ} {a : ℤ} {n : ℕ} (x : C.X n) (hx : x ∈ Zr Fl (r + 2) a n) :
    mkE Fl x (Zr_anti Fl (by omega) a n hx) ∈ LinearMap.ker (dr Fl r a n) := by
  rw [LinearMap.mem_ker, dr_mkE, mkE_eq_zero]
  refine Submodule.mem_sup_left ⟨Fl.F_congr (by push_cast; ring) hx.2, ?_⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  rcases n with _ | n
  · have h : dO C (0 - 1) (dO C 0 x) = 0 := by rw [dO_zero]
    rw [h]
    exact zero_mem _
  · have h : dO C (n + 1 - 1) (dO C (n + 1) x) = 0 := dO_dI C n x
    rw [h]
    exact zero_mem _

/-- Representatives of page `r + 2` give homology classes of page `r + 1`. -/
def toPageHomology (r : ℕ) (a : ℤ) (n : ℕ) : Zr Fl (r + 2) a n →ₗ[R] pageHomology Fl r a n :=
  ((LinearMap.range (drIn Fl r a n)).comap (LinearMap.ker (dr Fl r a n)).subtype).mkQ ∘ₗ
    LinearMap.codRestrict (LinearMap.ker (dr Fl r a n))
      ((((Bd Fl r a n).comap (Zr Fl (r + 1) a n).subtype).mkQ) ∘ₗ
        Submodule.inclusion (Zr_anti Fl (by omega) a n))
      (fun x => mem_ker_dr Fl x.1 x.2)

theorem toPageHomology_apply (r : ℕ) (a : ℤ) (n : ℕ) (x : Zr Fl (r + 2) a n) :
    toPageHomology Fl r a n x = Submodule.Quotient.mk ⟨mkE Fl x.1 (Zr_anti Fl (by omega) a n x.2),
      mem_ker_dr Fl x.1 x.2⟩ := rfl

theorem toPageHomology_surjective (r : ℕ) (a : ℤ) (n : ℕ) :
    Function.Surjective (toPageHomology Fl r a n) := by
  intro h
  obtain ⟨⟨e, he⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl e
  have he' := he
  rw [LinearMap.mem_ker, dr_mkE, mkE_eq_zero] at he'
  obtain ⟨y, hyZ, hxy⟩ : ∃ y : C.X n, y ∈ Zr Fl r (a - 1) n ∧
      dO C n x - dO C n y ∈ Fl.F (a - (r + 1) - 1) (n - 1) := by
    rcases n with _ | m
    · refine ⟨0, zero_mem _, ?_⟩
      rw [dO_zero, map_zero, sub_zero]
      exact zero_mem _
    · obtain ⟨z, hz, t, ht, hzt⟩ := Submodule.mem_sup.mp he'
      obtain ⟨y, hy, rfl⟩ := ht
      refine ⟨y, ⟨Fl.F_congr (by ring) hy.1, Fl.F_congr (by ring) hy.2⟩, ?_⟩
      have : dO C (m + 1) x - dO C (m + 1) y = z := by
        rw [← hzt]
        exact add_sub_cancel_right z (dI C m y)
      rw [this]
      exact hz.1
  have hx' : x - y ∈ Zr Fl (r + 2) a n := by
    refine ⟨sub_mem hx.1 (Fl.mono (by omega) _ hyZ.1), ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_sub]
    exact Fl.F_congr (by push_cast; ring) hxy
  refine ⟨⟨x - y, hx'⟩, ?_⟩
  rw [toPageHomology_apply]
  congr 2
  rw [mkE_eq_iff]
  have : x - y - x = -y := by abel
  rw [this]
  exact neg_mem (Zr_le_Bd Fl hyZ)

theorem ker_toPageHomology (r : ℕ) (a : ℤ) (n : ℕ) :
    LinearMap.ker (toPageHomology Fl r a n) = (Bd Fl (r + 1) a n).comap (Zr Fl (r + 2) a n).subtype := by
  ext ⟨x, hx⟩
  rw [LinearMap.mem_ker, toPageHomology_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_subtype, LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨w, hwZ, rfl⟩ := mkE_surjective Fl w
    rw [drIn_mkE, mkE_eq_iff] at hw
    change dI C n w - x ∈ Bd Fl r a n at hw
    show x ∈ Bd Fl (r + 1) a n
    obtain ⟨z, hz, t, ht, hzt⟩ := Submodule.mem_sup.mp hw
    obtain ⟨y, hy, rfl⟩ := ht
    have hxe : x = dI C n w - z - dI C n y := by rw [sub_sub, hzt]; abel
    have hy' : y ∈ Zr Fl (r + 1) (a + (r + 1)) (n + 1) :=
      ⟨Fl.mono (by omega) _ hy.1, Fl.F_congr (by push_cast; ring) hy.2⟩
    have hz' : -z ∈ Zr Fl (r + 1) (a - 1) n := by
      refine ⟨neg_mem hz.1, ?_⟩
      have hdz : dO C n (-z) = dO C n x := by
        rw [hxe, map_sub, map_sub, map_neg, dO_dI, dO_dI]
        abel
      rw [SetLike.mem_coe, Submodule.mem_comap, hdz]
      exact Fl.F_congr (by push_cast; ring) hx.2
    rw [hxe]
    have : dI C n w - z - dI C n y = -z + dI C n (w - y) := by rw [map_sub]; abel
    rw [this]
    exact Submodule.add_mem_sup hz' ⟨w - y, sub_mem hwZ hy', rfl⟩
  · intro hB
    change x ∈ Bd Fl (r + 1) a n at hB
    obtain ⟨z, hz, t, ht, hzt⟩ := Submodule.mem_sup.mp hB
    obtain ⟨w, hw, rfl⟩ := ht
    refine ⟨mkE Fl w hw, ?_⟩
    rw [drIn_mkE, mkE_eq_iff]
    change dI C n w - x ∈ Bd Fl r a n
    have : dI C n w - x = -z := by rw [← hzt]; abel
    rw [this]
    exact neg_mem (Zr_le_Bd Fl (Zr_anti Fl (Nat.le_succ r) _ n hz))

/-- `filtered-chain-spectral-sequence` (next page): `E^{r+2}_{a,n}` is the homology of `d_{r+1}`
at `(a, n)`, the isomorphism sending a representative `x` to the class of the same `x`. -/
noncomputable def nextPageEquiv (r : ℕ) (a : ℤ) (n : ℕ) :
    E Fl (r + 1) a n ≃ₗ[R] pageHomology Fl r a n :=
  (Submodule.quotEquivOfEq _ _ (ker_toPageHomology Fl r a n).symm).trans
    ((toPageHomology Fl r a n).quotKerEquivOfSurjective (toPageHomology_surjective Fl r a n))

theorem nextPageEquiv_mkE (r : ℕ) (a : ℤ) (n : ℕ) (x : C.X n) (hx : x ∈ Zr Fl (r + 2) a n) :
    nextPageEquiv Fl r a n (mkE Fl x hx) = Submodule.Quotient.mk
      ⟨mkE Fl x (Zr_anti Fl (by omega) a n hx), mem_ker_dr Fl x hx⟩ := rfl

/-! ### The first page -/

/-- `d` restricted to `F_a`, outgoing. -/
def dF (a : ℤ) (n : ℕ) : Fl.F a n →ₗ[R] Fl.F a (n - 1) :=
  (dO C n).restrict fun x hx => Fl.d_mem a n x hx

/-- The graded piece `Gr_a C_n = F_a C_n / F_{a-1} C_n`. -/
abbrev Gr (a : ℤ) (n : ℕ) := SubQuot (Fl.F a n) (Fl.F (a - 1) n)

/-- The differential of `Gr_a C`, outgoing from degree `n`. -/
def dGr (a : ℤ) (n : ℕ) : Gr Fl a n →ₗ[R] Gr Fl a (n - 1) :=
  Submodule.mapQ _ _ (dF Fl a n) fun x hx => Fl.d_mem (a - 1) n x.1 hx

/-- The differential of `Gr_a C`, incoming into degree `n`. -/
def dGrIn (a : ℤ) (n : ℕ) : Gr Fl a (n + 1) →ₗ[R] Gr Fl a n :=
  Submodule.mapQ _ _ ((dI C n).restrict fun x hx => Fl.dI_mem a n x hx)
    fun x hx => Fl.dI_mem (a - 1) n x.1 hx

/-- `Hₙ(F_a/F_{a-1})`. -/
abbrev HGr (a : ℤ) (n : ℕ) := SubQuot (LinearMap.ker (dGr Fl a n)) (LinearMap.range (dGrIn Fl a n))

theorem mem_ker_dGr (a : ℤ) (n : ℕ) (x : C.X n) (hx : x ∈ Zr Fl 1 a n) :
    (Submodule.Quotient.mk ⟨x, hx.1⟩ : Gr Fl a n) ∈ LinearMap.ker (dGr Fl a n) := by
  rw [LinearMap.mem_ker]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Fl.F_congr (by push_cast; ring) hx.2)

/-- First-page representatives give graded homology classes. -/
def toHGr (a : ℤ) (n : ℕ) : Zr Fl 1 a n →ₗ[R] HGr Fl a n :=
  ((LinearMap.range (dGrIn Fl a n)).comap (LinearMap.ker (dGr Fl a n)).subtype).mkQ ∘ₗ
    LinearMap.codRestrict (LinearMap.ker (dGr Fl a n))
      (((Fl.F (a - 1) n).comap (Fl.F a n).subtype).mkQ ∘ₗ
        Submodule.inclusion (fun _ hx => hx.1))
      (fun x => mem_ker_dGr Fl a n x.1 x.2)

theorem toHGr_apply (a : ℤ) (n : ℕ) (x : Zr Fl 1 a n) :
    toHGr Fl a n x = Submodule.Quotient.mk ⟨Submodule.Quotient.mk ⟨x.1, x.2.1⟩,
      mem_ker_dGr Fl a n x.1 x.2⟩ := rfl

theorem toHGr_surjective (a : ℤ) (n : ℕ) : Function.Surjective (toHGr Fl a n) := by
  intro h
  obtain ⟨⟨g, hg⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ g
  rw [LinearMap.mem_ker] at hg
  have hd : dO C n x ∈ Fl.F (a - 1) (n - 1) :=
    (Submodule.Quotient.mk_eq_zero ((Fl.F (a - 1) (n - 1)).comap (Fl.F a (n - 1)).subtype)
      (x := (⟨dO C n x, Fl.d_mem a n x hx⟩ : Fl.F a (n - 1)))).mp hg
  exact ⟨⟨x, hx, Fl.F_congr (by push_cast; ring) hd⟩, rfl⟩

theorem ker_toHGr (a : ℤ) (n : ℕ) :
    LinearMap.ker (toHGr Fl a n) = (Bd Fl 0 a n).comap (Zr Fl 1 a n).subtype := by
  ext ⟨x, hx⟩
  rw [LinearMap.mem_ker, toHGr_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_subtype, LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨⟨w, hwF⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have hw' := hw
    change Submodule.Quotient.mk (⟨dI C n w, Fl.dI_mem a n w hwF⟩ : Fl.F a n) =
      Submodule.Quotient.mk ⟨x, hx.1⟩ at hw'
    rw [Submodule.Quotient.eq] at hw'
    change dI C n w - x ∈ Fl.F (a - 1) n at hw'
    show x ∈ Bd Fl 0 a n
    have : x = -(dI C n w - x) + dI C n w := by abel
    rw [this]
    refine Submodule.add_mem_sup ⟨neg_mem hw', ?_⟩ ⟨w, ⟨Fl.F_congr (by simp) hwF, ?_⟩, rfl⟩
    · rw [SetLike.mem_coe, Submodule.mem_comap]
      exact Fl.F_congr (by push_cast; ring) (Fl.d_mem _ n _ (neg_mem hw'))
    · rw [SetLike.mem_coe, Submodule.mem_comap]
      exact Fl.F_congr (by push_cast; ring) (Fl.d_mem a (n + 1) w hwF)
  · intro hB
    change x ∈ Bd Fl 0 a n at hB
    obtain ⟨z, hz, t, ht, hzt⟩ := Submodule.mem_sup.mp hB
    obtain ⟨w, hw, rfl⟩ := ht
    have hwF : w ∈ Fl.F a (n + 1) := Fl.F_congr (by push_cast; ring) hw.1
    refine ⟨Submodule.Quotient.mk ⟨w, hwF⟩, ?_⟩
    change Submodule.Quotient.mk (⟨dI C n w, Fl.dI_mem a n w hwF⟩ : Fl.F a n) =
      Submodule.Quotient.mk ⟨x, hx.1⟩
    rw [Submodule.Quotient.eq]
    change dI C n w - x ∈ Fl.F (a - 1) n
    have : dI C n w - x = -z := by rw [← hzt]; abel
    rw [this]
    exact neg_mem hz.1

/-- `filtered-chain-spectral-sequence` (first page): `E¹_{a,n} ≃ Hₙ(F_aC/F_{a-1}C)`, the
representative `x` going to the class of `[x]`. -/
noncomputable def firstPageEquiv (a : ℤ) (n : ℕ) : E Fl 0 a n ≃ₗ[R] HGr Fl a n :=
  (Submodule.quotEquivOfEq _ _ (ker_toHGr Fl a n).symm).trans
    ((toHGr Fl a n).quotKerEquivOfSurjective (toHGr_surjective Fl a n))

/-! ### Degreewise convergence -/

/-- First-quadrant hypotheses: `F_a C = 0` for `a < 0` and `F_n C_n = C_n`. -/
structure FirstQuadrant : Prop where
  neg : ∀ a : ℤ, a < 0 → ∀ n, Fl.F a n = ⊥
  top : ∀ n : ℕ, Fl.F n n = ⊤

variable {Fl}

theorem FirstQuadrant.F_top (hF : FirstQuadrant Fl) {a : ℤ} {n : ℕ} (h : (n : ℤ) ≤ a) :
    Fl.F a n = ⊤ :=
  top_le_iff.mp ((hF.top n).symm.le.trans (Fl.mono h n))

/-- The class in `Hₙ` of a cycle. -/
def hcls {n : ℕ} (x : C.X n) (hx : dO C n x = 0) : Hc C n :=
  Submodule.Quotient.mk ⟨x, hx⟩

theorem mem_FH {a : ℤ} {n : ℕ} (x : C.X n) (hx : dO C n x = 0) (ha : x ∈ Fl.F a n) :
    hcls x hx ∈ FH Fl a n :=
  ⟨⟨x, hx⟩, ha, rfl⟩

theorem FH_mono {a b : ℤ} (h : a ≤ b) (n : ℕ) : FH Fl a n ≤ FH Fl b n :=
  Submodule.map_mono fun _ hx => Fl.mono h n hx

theorem FH_neg (hF : FirstQuadrant Fl) {a : ℤ} (ha : a < 0) (n : ℕ) : FH Fl a n = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨z, hz, rfl⟩
  have : (z : C.X n) = 0 := by
    have := hz
    rw [SetLike.mem_coe, Submodule.mem_comap, hF.neg a ha n] at this
    exact (Submodule.mem_bot R).mp this
  have hz0 : z = 0 := Subtype.ext this
  rw [hz0, map_zero]
  exact zero_mem _

theorem FH_top (hF : FirstQuadrant Fl) (n : ℕ) : FH Fl n n = ⊤ := by
  rw [eq_top_iff]
  rintro h -
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  refine ⟨z, ?_, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, hF.top n]
  trivial

theorem dO_eq_zero_of_mem_Zr (hF : FirstQuadrant Fl) {r : ℕ} {a : ℤ} {n : ℕ} (har : a ≤ r)
    {x : C.X n} (hx : x ∈ Zr Fl (r + 1) a n) : dO C n x = 0 := by
  have := hx.2
  rw [SetLike.mem_coe, Submodule.mem_comap, hF.neg _ (by push_cast; omega)] at this
  exact (Submodule.mem_bot R).mp this

variable (Fl)

/-- The representatives of `E^{r+1}_{a,n}` give classes of `F_aHₙ/F_{a-1}Hₙ` (for `r ≥ a`). -/
def toGrH (hF : FirstQuadrant Fl) (r : ℕ) (a : ℤ) (n : ℕ) (har : a ≤ r) :
    Zr Fl (r + 1) a n →ₗ[R] SubQuot (FH Fl a n) (FH Fl (a - 1) n) where
  toFun x := Submodule.Quotient.mk ⟨hcls x.1 (dO_eq_zero_of_mem_Zr hF har x.2),
    mem_FH _ _ x.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toGrH_surjective (hF : FirstQuadrant Fl) (r : ℕ) (a : ℤ) (n : ℕ) (har : a ≤ r) :
    Function.Surjective (toGrH Fl hF r a n har) := by
  intro g
  obtain ⟨⟨h, hh⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ g
  obtain ⟨⟨z, hz⟩, hzF, rfl⟩ := hh
  refine ⟨⟨z, hzF, ?_⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mem_ker.mp hz]
  exact zero_mem _

theorem ker_toGrH (hF : FirstQuadrant Fl) (r : ℕ) (a : ℤ) (n : ℕ) (har : a ≤ r)
    (hrn : (n : ℤ) + 1 ≤ a + r) :
    LinearMap.ker (toGrH Fl hF r a n har) = (Bd Fl r a n).comap (Zr Fl (r + 1) a n).subtype := by
  ext ⟨x, hx⟩
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
  change Submodule.Quotient.mk _ = 0 ↔ x ∈ Bd Fl r a n
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
  have hx0 := dO_eq_zero_of_mem_Zr hF har hx
  constructor
  · rintro ⟨⟨z, hz⟩, hzF, hzx⟩
    -- `x - z = d y`
    have : (⟨x, hx0⟩ : LinearMap.ker (dO C n)) - ⟨z, hz⟩ ∈
        (LinearMap.range (dI C n)).comap (LinearMap.ker (dO C n)).subtype :=
      (Submodule.Quotient.eq _).mp hzx.symm
    obtain ⟨y, hy⟩ := this
    have hxe : x = z + dI C n y := by
      have := congrArg id hy
      change dI C n y = x - z at this
      rw [this]; abel
    rw [hxe]
    refine Submodule.add_mem_sup ⟨hzF, ?_⟩ ⟨y, ⟨?_, ?_⟩, rfl⟩
    · rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mem_ker.mp hz]
      exact zero_mem _
    · rw [hF.F_top (by push_cast; omega)]
      trivial
    · rw [SetLike.mem_coe, Submodule.mem_comap]
      have : dO C (n + 1) y = x - z := by
        change dI C n y = x - z
        rw [hxe]; abel
      rw [this]
      exact Fl.F_congr (by ring) (sub_mem hx.1 (Fl.mono (by omega) n hzF))
  · intro hB
    obtain ⟨z, hz, t, ht, hzt⟩ := Submodule.mem_sup.mp hB
    obtain ⟨y, -, rfl⟩ := ht
    have hz0 : dO C n z = 0 := by
      have := hz.2
      rw [SetLike.mem_coe, Submodule.mem_comap, hF.neg _ (by omega)] at this
      exact (Submodule.mem_bot R).mp this
    refine ⟨⟨z, hz0⟩, hz.1, ?_⟩
    change hcls z hz0 = hcls x hx0
    refine (Submodule.Quotient.eq _).mpr ⟨-y, ?_⟩
    change dI C n (-y) = z - x
    rw [map_neg, ← hzt]; abel

/-- `filtered-chain-degreewise-convergence`: for `r ≥ a` and `a + r ≥ n + 1`, the page is
`E^{r+1}_{a,n} ≅ F_aHₙ(C)/F_{a-1}Hₙ(C)`, induced by the surviving cycle. -/
noncomputable def convergenceEquiv (hF : FirstQuadrant Fl) (r : ℕ) (a : ℤ) (n : ℕ) (har : a ≤ r)
    (hrn : (n : ℤ) + 1 ≤ a + r) : E Fl r a n ≃ₗ[R] SubQuot (FH Fl a n) (FH Fl (a - 1) n) :=
  (Submodule.quotEquivOfEq _ _ (ker_toGrH Fl hF r a n har hrn).symm).trans
    ((toGrH Fl hF r a n har).quotKerEquivOfSurjective (toGrH_surjective Fl hF r a n har))

/-! ### Naturality in filtered chain maps -/

section Naturality

variable {D : ChainComplex (ModuleCat.{u} R) ℕ} {Fl} (Gl : Filtration D)

theorem chain_comm_apply (φ : C ⟶ D) (i j : ℕ) (x : C.X i) :
    (D.d i j).hom ((φ.f i).hom x) = (φ.f j).hom ((C.d i j).hom x) := by
  have := congrArg (fun ψ => ModuleCat.Hom.hom ψ x) (φ.comm i j)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
  exact this

/-- A filtration-preserving chain map. -/
structure FilteredHom (Fl : Filtration C) (Gl : Filtration D) where
  /-- the chain map -/
  φ : C ⟶ D
  mem : ∀ a n x, x ∈ Fl.F a n → (φ.f n).hom x ∈ Gl.F a n

variable {Gl} (Φ : FilteredHom Fl Gl)

theorem FilteredHom.mem_Zr {r : ℕ} {a : ℤ} {n : ℕ} {x : C.X n} (hx : x ∈ Zr Fl r a n) :
    (Φ.φ.f n).hom x ∈ Zr Gl r a n := by
  refine ⟨Φ.mem a n x hx.1, ?_⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  change (D.d n (n - 1)).hom ((Φ.φ.f n).hom x) ∈ _
  rw [chain_comm_apply]
  exact Φ.mem _ _ _ hx.2

theorem FilteredHom.mem_Bd {r : ℕ} {a : ℤ} {n : ℕ} {x : C.X n} (hx : x ∈ Bd Fl r a n) :
    (Φ.φ.f n).hom x ∈ Bd Gl r a n := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨w, hw, rfl⟩ := hz
  rw [map_add]
  refine Submodule.add_mem_sup (Φ.mem_Zr hy) ⟨(Φ.φ.f (n + 1)).hom w, Φ.mem_Zr hw, ?_⟩
  exact chain_comm_apply Φ.φ (n + 1) n w

/-- The induced map on pages. -/
def FilteredHom.Emap (r : ℕ) (a : ℤ) (n : ℕ) : E Fl r a n →ₗ[R] E Gl r a n :=
  Submodule.mapQ _ _ (((Φ.φ.f n).hom).restrict fun _ hx => Φ.mem_Zr hx) fun _ hx => Φ.mem_Bd hx

theorem FilteredHom.Emap_mkE (r : ℕ) (a : ℤ) (n : ℕ) (x : C.X n) (hx : x ∈ Zr Fl (r + 1) a n) :
    Φ.Emap r a n (mkE Fl x hx) = mkE Gl ((Φ.φ.f n).hom x) (Φ.mem_Zr hx) := rfl

/-- The induced maps commute with the page differentials. -/
theorem FilteredHom.Emap_dr (r : ℕ) (a : ℤ) (n : ℕ) :
    Φ.Emap r (a - (r + 1)) (n - 1) ∘ₗ dr Fl r a n = dr Gl r a n ∘ₗ Φ.Emap r a n := by
  ext ⟨x, hx⟩
  change mkE Gl ((Φ.φ.f (n - 1)).hom (dO C n x)) _ = mkE Gl (dO D n ((Φ.φ.f n).hom x)) _
  congr 1
  exact (chain_comm_apply Φ.φ n (n - 1) x).symm

end Naturality

end StableAdams.ArithmeticFractureSquare.FilteredSpectral
