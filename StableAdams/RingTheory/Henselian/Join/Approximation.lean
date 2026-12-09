module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Approximation for two local subrings of a field

Let `Z` be a field and `R₁, R₂ ⊆ Z` local subrings.  Write `IsMax R x` for "`x ∈ R` lies in the
maximal ideal of `R`".  Assume

* (AA) every `y ∈ Z` is `a + b` with `IsMax R₁ a`, `IsMax R₂ b`;
* (GEN) every `z ∈ Z` is a quotient `t / s` with `t, s ∈ R₁ ∩ R₂`.

Then for all nonzero `c₁, c₂ ∈ R₁ ∩ R₂`, every nonzero `z ∈ Z` is a product
`(1 + c₁ a) (1 + c₂ b)` with `IsMax R₁ a`, `IsMax R₂ b` (`good_of_ne_zero`).

Consequently, if the elements `1 + cᵢ a` are `ℓ`-th powers, every nonzero element of `Z` is an
`ℓ`-th power (`exists_pow_eq`); and in characteristic `p`, if the maximal ideals lie in the image
of `x ↦ x ^ p - x`, so does all of `Z` (`exists_pow_sub_eq`).
-/

namespace StableAdams.HenselianJoin

open IsLocalRing

universe u

variable {Z : Type u} [Field Z]

/-- `x` lies in the maximal ideal of the local subring `R`. -/
def IsMax (R : Subring Z) [IsLocalRing R] (x : Z) : Prop :=
  ∃ h : x ∈ R, (⟨x, h⟩ : R) ∈ maximalIdeal R

section IsMax

variable {R : Subring Z} [IsLocalRing R]

theorem IsMax.add {x y : Z} (hx : IsMax R x) (hy : IsMax R y) : IsMax R (x + y) :=
  ⟨R.add_mem hx.1 hy.1, (maximalIdeal R).add_mem hx.2 hy.2⟩

theorem IsMax.neg {x : Z} (hx : IsMax R x) : IsMax R (-x) :=
  ⟨R.neg_mem hx.1, (maximalIdeal R).neg_mem hx.2⟩

theorem IsMax.mul_left {r x : Z} (hr : r ∈ R) (hx : IsMax R x) : IsMax R (r * x) :=
  ⟨R.mul_mem hr hx.1, (maximalIdeal R).mul_mem_left (⟨r, hr⟩ : R) hx.2⟩

theorem IsMax.mul_right {r x : Z} (hr : r ∈ R) (hx : IsMax R x) : IsMax R (x * r) := by
  rw [mul_comm]; exact hx.mul_left hr

/-- `1 + x` is a unit of `R` when `x` is in the maximal ideal. -/
theorem IsMax.isUnit_one_add {x : Z} (hx : IsMax R x) :
    IsUnit (⟨1 + x, R.add_mem R.one_mem hx.1⟩ : R) := by
  by_contra hc
  have h1 : (⟨1 + x, R.add_mem R.one_mem hx.1⟩ : R) ∈ maximalIdeal R := (mem_maximalIdeal _).2 hc
  have : (1 : R) ∈ maximalIdeal R := by
    have e : (1 : R) = ⟨1 + x, R.add_mem R.one_mem hx.1⟩ - ⟨x, hx.1⟩ := by ext; simp
    rw [e]; exact (maximalIdeal R).sub_mem h1 hx.2
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem IsMax.one_add_ne_zero {x : Z} (hx : IsMax R x) : 1 + x ≠ 0 := fun h => by
  have := hx.isUnit_one_add.ne_zero
  exact this (Subtype.ext h)

/-- The inverse of a unit of `R`, as an element of `R`. -/
theorem inv_mem_of_isUnit {x : Z} {hx : x ∈ R} (hu : IsUnit (⟨x, hx⟩ : R)) : x⁻¹ ∈ R := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hu
  have : x * (y : Z) = 1 := congrArg Subtype.val hy
  rw [inv_eq_of_mul_eq_one_right this]; exact y.2

/-- `(1 + x)⁻¹ = 1 - x / (1 + x)`, with `x / (1 + x)` in the maximal ideal. -/
theorem IsMax.inv_one_add {x : Z} (hx : IsMax R x) :
    ∃ x', IsMax R x' ∧ (1 + x)⁻¹ = 1 + x' := by
  have hu := hx.isUnit_one_add
  have hi : (1 + x)⁻¹ ∈ R := inv_mem_of_isUnit hu
  refine ⟨-(x * (1 + x)⁻¹), (hx.mul_right hi).neg, ?_⟩
  have h0 := hx.one_add_ne_zero
  field_simp
  ring

end IsMax

variable (R₁ R₂ : Subring Z) [IsLocalRing R₁] [IsLocalRing R₂]

/-- `z = (1 + c₁ a) (1 + c₂ b)` with `a`, `b` in the respective maximal ideals. -/
def Good (c₁ c₂ z : Z) : Prop :=
  ∃ a b, IsMax R₁ a ∧ IsMax R₂ b ∧ z = (1 + c₁ * a) * (1 + c₂ * b)

variable {R₁ R₂} {c₁ c₂ : Z}

theorem Good.mul (hc₁ : c₁ ∈ R₁) (hc₂ : c₂ ∈ R₂) {z w : Z} (hz : Good R₁ R₂ c₁ c₂ z)
    (hw : Good R₁ R₂ c₁ c₂ w) : Good R₁ R₂ c₁ c₂ (z * w) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hz
  obtain ⟨a', b', ha', hb', rfl⟩ := hw
  refine ⟨a + a' + c₁ * a * a', b + b' + c₂ * b * b', (ha.add ha').add
    ((ha.mul_left hc₁).mul_right ha'.1), (hb.add hb').add ((hb.mul_left hc₂).mul_right hb'.1), ?_⟩
  ring

theorem Good.inv (hc₁ : c₁ ∈ R₁) (hc₂ : c₂ ∈ R₂) {z : Z} (hz : Good R₁ R₂ c₁ c₂ z) :
    Good R₁ R₂ c₁ c₂ z⁻¹ := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hz
  obtain ⟨a', ha', ea⟩ := (ha.mul_left hc₁).inv_one_add
  obtain ⟨b', hb', eb⟩ := (hb.mul_left hc₂).inv_one_add
  -- `c₁ a' ` form: `a' = c₁ * a''` with `a'' = -(a * (1 + c₁ a)⁻¹)`
  have hu₁ := (ha.mul_left hc₁).isUnit_one_add
  have hu₂ := (hb.mul_left hc₂).isUnit_one_add
  have hi₁ : (1 + c₁ * a)⁻¹ ∈ R₁ := inv_mem_of_isUnit hu₁
  have hi₂ : (1 + c₂ * b)⁻¹ ∈ R₂ := inv_mem_of_isUnit hu₂
  have h₁ := (ha.mul_left hc₁).one_add_ne_zero
  have h₂ := (hb.mul_left hc₂).one_add_ne_zero
  refine ⟨-(a * (1 + c₁ * a)⁻¹), -(b * (1 + c₂ * b)⁻¹), (ha.mul_right hi₁).neg,
    (hb.mul_right hi₂).neg, ?_⟩
  field_simp
  ring

/-- **The approximation theorem.** -/
theorem good_of_ne_zero
    (hAA : ∀ y : Z, ∃ a b, IsMax R₁ a ∧ IsMax R₂ b ∧ y = a + b)
    (hGEN : ∀ z : Z, ∃ t s, t ∈ R₁ ∧ t ∈ R₂ ∧ s ∈ R₁ ∧ s ∈ R₂ ∧ z = t / s)
    (hc₁ : c₁ ∈ R₁) (hc₁' : c₁ ∈ R₂) (hc₂ : c₂ ∈ R₁) (hc₂' : c₂ ∈ R₂) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0)
    {z : Z} (hz : z ≠ 0) : Good R₁ R₂ c₁ c₂ z := by
  -- elements of `R₁ ∩ R₂`
  have key : ∀ r, r ∈ R₁ → r ∈ R₂ → r ≠ 0 → Good R₁ R₂ c₁ c₂ r := by
    intro r hr₁ hr₂ hr0
    obtain ⟨a, b, ha, hb, hab⟩ := hAA (c₁ * c₂ * r)⁻¹
    have ha' : IsMax R₁ (c₂ * r * a) := ha.mul_left (R₁.mul_mem hc₂ hr₁)
    have hb' : IsMax R₂ (c₁ * b) := hb.mul_left hc₁'
    have h1 : 1 = c₁ * (c₂ * r * a) + c₂ * r * (c₁ * b) := by
      have : c₁ * c₂ * r ≠ 0 := mul_ne_zero (mul_ne_zero h₁ h₂) hr0
      have e := congrArg (fun y => c₁ * c₂ * r * y) hab
      simp only [mul_inv_cancel₀ this] at e
      rw [e]; ring
    have hα : IsMax R₁ ((1 - r) * (c₂ * r * a)) := ha'.mul_left (R₁.sub_mem R₁.one_mem hr₁)
    have hβ : IsMax R₂ ((1 - r) * (c₁ * b)) := hb'.mul_left (R₂.sub_mem R₂.one_mem hr₂)
    set α := (1 - r) * (c₂ * r * a)
    set β := (1 - r) * (c₁ * b)
    have e : 1 - c₁ * α = r * (1 + c₂ * β) := by
      have : (1 - r) = (1 - r) * (c₁ * (c₂ * r * a) + c₂ * r * (c₁ * b)) := by
        rw [← h1, mul_one]
      simp only [α, β]; linear_combination this
    have hβ0 := (hβ.mul_left hc₂').one_add_ne_zero
    have hu := (hβ.mul_left hc₂').isUnit_one_add
    have hi : (1 + c₂ * β)⁻¹ ∈ R₂ := inv_mem_of_isUnit hu
    refine ⟨-α, -(β * (1 + c₂ * β)⁻¹), hα.neg, (hβ.mul_right hi).neg, ?_⟩
    have : r = (1 - c₁ * α) * (1 + c₂ * β)⁻¹ := by
      rw [e, mul_assoc, mul_inv_cancel₀ hβ0, mul_one]
    rw [this]
    field_simp
    ring
  obtain ⟨t, s, ht₁, ht₂, hs₁, hs₂, rfl⟩ := hGEN z
  have hs0 : s ≠ 0 := fun h => hz (by rw [h, div_zero])
  have ht0 : t ≠ 0 := fun h => hz (by rw [h, zero_div])
  rw [div_eq_mul_inv]
  exact (key t ht₁ ht₂ ht0).mul hc₁ hc₂' ((key s hs₁ hs₂ hs0).inv hc₁ hc₂')

/-- **Kummer consequence.** -/
theorem exists_pow_eq_of_good {ℓ : ℕ}
    (hK₁ : ∀ a, IsMax R₁ a → ∃ x : Z, x ^ ℓ = 1 + c₁ * a)
    (hK₂ : ∀ b, IsMax R₂ b → ∃ x : Z, x ^ ℓ = 1 + c₂ * b) {z : Z}
    (hz : Good R₁ R₂ c₁ c₂ z) : ∃ x : Z, x ^ ℓ = z := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hz
  obtain ⟨x, hx⟩ := hK₁ a ha
  obtain ⟨y, hy⟩ := hK₂ b hb
  exact ⟨x * y, by rw [mul_pow, hx, hy]⟩

/-- **Artin–Schreier consequence.** -/
theorem exists_pow_sub_eq_of_approx (p : ℕ) [Fact p.Prime] [CharP Z p]
    (hAA : ∀ y : Z, ∃ a b, IsMax R₁ a ∧ IsMax R₂ b ∧ y = a + b)
    (hA₁ : ∀ a, IsMax R₁ a → ∃ x : Z, x ^ p - x = a)
    (hA₂ : ∀ b, IsMax R₂ b → ∃ x : Z, x ^ p - x = b) (z : Z) : ∃ x : Z, x ^ p - x = z := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hAA z
  obtain ⟨x, hx⟩ := hA₁ a ha
  obtain ⟨y, hy⟩ := hA₂ b hb
  exact ⟨x + y, by rw [add_pow_char, ← hx, ← hy]; ring⟩

end StableAdams.HenselianJoin
