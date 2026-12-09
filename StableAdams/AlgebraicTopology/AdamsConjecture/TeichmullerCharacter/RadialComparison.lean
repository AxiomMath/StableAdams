module

public import Mathlib.Topology.Homotopy.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The radial comparison `T ⊂ ℂˣ`
-/

open unitInterval

namespace StableAdams.ArithmeticFractureSquare.Radial

/-- The inclusion `i : T → ℂˣ`. -/
noncomputable def incl : Circle →* ℂˣ := Circle.toUnits

theorem continuous_incl : Continuous incl := by
  refine Units.continuous_iff.mpr ⟨continuous_subtype_val, ?_⟩
  have h : Continuous fun x : Circle => ((x : ℂ))⁻¹ :=
    continuous_subtype_val.inv₀ fun z => Circle.coe_ne_zero z
  convert h using 1
  funext x
  simp [incl]

theorem norm_units_pos (z : ℂˣ) : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero

/-- The radial retraction `r(z) = z / |z|`. -/
noncomputable def retr : ℂˣ →* Circle where
  toFun z := ⟨(z : ℂ) / ‖(z : ℂ)‖, by
    simp [Submonoid.unitSphere, (norm_units_pos z).ne']⟩
  map_one' := by ext; simp
  map_mul' z w := by
    apply Circle.ext
    change ((z * w : ℂˣ) : ℂ) / ‖((z * w : ℂˣ) : ℂ)‖ =
      ((z : ℂ) / ‖(z : ℂ)‖) * ((w : ℂ) / ‖(w : ℂ)‖)
    have hz : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_units_pos z).ne'
    have hw : (‖(w : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_units_pos w).ne'
    rw [Units.val_mul, norm_mul]
    push_cast
    field_simp

@[simp] theorem retr_coe (z : ℂˣ) : ((retr z : Circle) : ℂ) = (z : ℂ) / ‖(z : ℂ)‖ := rfl

theorem continuous_retr : Continuous retr := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun z : ℂˣ => (z : ℂ) := Units.continuous_val
  exact h1.div (Complex.continuous_ofReal.comp (continuous_norm.comp h1))
    fun z => by exact_mod_cast (norm_units_pos z).ne'

theorem retr_incl (z : Circle) : retr (incl z) = z := by
  ext
  simp [incl]

/-- The positive real multiplier `(1 - s) + s/|z|`. -/
noncomputable def mult (s : I) (z : ℂˣ) : ℝ := (1 - s) + s / ‖(z : ℂ)‖

theorem mult_pos (s : I) (z : ℂˣ) : 0 < mult s z := by
  unfold mult
  have h0 := s.2.1
  have h1 := s.2.2
  rcases lt_or_eq_of_le h1 with h | h
  · have : 0 < 1 - (s : ℝ) := by linarith
    positivity
  · rw [h]
    simp [norm_units_pos z]

/-- The homotopy `H(s, z) = z ((1 - s) + s/|z|)` in `ℂˣ`. -/
noncomputable def homotopyFun (p : I × ℂˣ) : ℂˣ :=
  Units.mk0 ((p.2 : ℂ) * (mult p.1 p.2 : ℂ)) (mul_ne_zero p.2.ne_zero
    (by exact_mod_cast (mult_pos p.1 p.2).ne'))

theorem continuous_homotopyFun : Continuous homotopyFun := by
  have hval : Continuous fun p : I × ℂˣ => ((p.2 : ℂ) * (mult p.1 p.2 : ℂ)) := by
    have h1 : Continuous fun p : I × ℂˣ => (p.2 : ℂ) := Units.continuous_val.comp continuous_snd
    have hm : Continuous fun p : I × ℂˣ => mult p.1 p.2 := by
      unfold mult
      have hs : Continuous fun p : I × ℂˣ => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
      exact (continuous_const.sub hs).add (hs.div (continuous_norm.comp h1)
        fun p => (norm_units_pos p.2).ne')
    exact h1.mul (Complex.continuous_ofReal.comp hm)
  refine Units.continuous_iff.mpr ⟨hval, ?_⟩
  exact hval.inv₀ fun p => mul_ne_zero p.2.ne_zero (by exact_mod_cast (mult_pos p.1 p.2).ne')

/-- `ℂˣ` deformation retracts onto `T`: a homotopy from the identity to `i ∘ r` fixing `T`. -/
noncomputable def deformation :
    ContinuousMap.HomotopyRel (ContinuousMap.id ℂˣ)
      ((⟨incl, continuous_incl⟩ : C(Circle, ℂˣ)).comp ⟨retr, continuous_retr⟩)
      (Set.range incl) where
  toFun := homotopyFun
  continuous_toFun := continuous_homotopyFun
  map_zero_left z := by ext; simp [homotopyFun, mult]
  map_one_left z := by
    ext
    simp [homotopyFun, mult, incl, div_eq_mul_inv, mul_comm]
  prop' s := by
    rintro _ ⟨w, rfl⟩
    ext
    simp [homotopyFun, mult, incl]

/-- `θ = i ∘ θ_T` as homomorphisms. -/
theorem theta_factor {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) :
    E.teich = incl.comp E.teichCircle := by
  ext a
  rfl

end StableAdams.ArithmeticFractureSquare.Radial
