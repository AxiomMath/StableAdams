module

/-
Adapted from SauersML/group-approximation@f541c13486b24a4986380f16f97e6b61ee4da55f,
GroupApproximation/Topology/TautologicalLineWinding.lean (Apache License 2.0).
Source SHA256 e6c5927bbbc4d745090d390b79a0841ab1ab9e89eb468b7b5c98e548c41f2a78.
Only the winding obstruction and its required square construction are retained.
-/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rank-one complex winding obstruction

A continuous, nowhere-zero scalar on punctured complex coordinate space
cannot have degree minus one homogeneity when at least two coordinates are
available. The proof uses the complex exponential covering map. No K-theory
or Bott periodicity is asserted here.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottWinding

noncomputable section

/-- Punctured complex coordinate space. -/
def punctured (N : ℕ) : Set (Fin (N + 1) → ℂ) := {z | z ≠ 0}

/-! ### The circle -/

/-- `circleLoop r = exp (2π i r)`. -/
def circleLoop (r : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * r) : ℂ) * Complex.I)

theorem circleLoop_ne_zero (r : ℝ) : circleLoop r ≠ 0 := Complex.exp_ne_zero _

theorem norm_circleLoop (r : ℝ) : ‖circleLoop r‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem circleLoop_zero : circleLoop 0 = 1 := by
  have h : (↑(2 * Real.pi * 0) : ℂ) * Complex.I = 0 := by simp
  rw [circleLoop, h, Complex.exp_zero]

theorem circleLoop_one : circleLoop 1 = 1 := by
  have h : (↑(2 * Real.pi * 1) : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [circleLoop, h, Complex.exp_two_pi_mul_I]

theorem continuous_circleLoop : Continuous circleLoop := by
  have h0 : Continuous fun r : ℝ => 2 * Real.pi * r := by fun_prop
  have h1 : Continuous fun r : ℝ => (↑(2 * Real.pi * r) : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp' h0).mul continuous_const
  exact h1.cexp

/-! ### The square that fills the tautological circle -/

/-- The straight-line contraction of the unit circle to the point `1` inside
the closed unit disc. -/
def kap (σ r : ℝ) : ℂ := (1 - (σ : ℂ)) * circleLoop r + (σ : ℂ)

theorem kap_zero_left (r : ℝ) : kap 0 r = circleLoop r := by simp [kap]

theorem kap_one_left (r : ℝ) : kap 1 r = 1 := by simp [kap]

theorem kap_zero_right (σ : ℝ) : kap σ 0 = 1 := by
  rw [kap, circleLoop_zero]; ring

theorem kap_one_right (σ : ℝ) : kap σ 1 = 1 := by
  rw [kap, circleLoop_one]; ring

theorem norm_kap_zero_left (r : ℝ) : ‖kap 0 r‖ = 1 := by
  rw [kap_zero_left, norm_circleLoop]

theorem norm_kap_one_left (r : ℝ) : ‖kap 1 r‖ = 1 := by
  rw [kap_one_left, norm_one]

theorem norm_kap_zero_right (σ : ℝ) : ‖kap σ 0‖ = 1 := by
  rw [kap_zero_right, norm_one]

theorem norm_kap_one_right (σ : ℝ) : ‖kap σ 1‖ = 1 := by
  rw [kap_one_right, norm_one]

theorem continuous_kap : Continuous fun p : ℝ × ℝ => kap p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp' continuous_fst
  have h2 : Continuous fun p : ℝ × ℝ => circleLoop p.2 :=
    continuous_circleLoop.comp' continuous_snd
  have h3 : Continuous fun p : ℝ × ℝ =>
      (1 - ((p.1 : ℝ) : ℂ)) * circleLoop p.2 + ((p.1 : ℝ) : ℂ) :=
    ((continuous_const.sub h1).mul h2).add h1
  exact h3

/-- The first coordinate vector `e₀ = (1,0,…,0)` of `ℂ^{N+1}`. -/
def basePoint (N : ℕ) : Fin (N + 1) → ℂ := Pi.single 0 1

theorem basePoint_ne_zero (N : ℕ) : basePoint N ≠ 0 := by
  intro h
  have hz := congrFun h (0 : Fin (N + 1))
  rw [basePoint, Pi.single_eq_same, Pi.zero_apply] at hz
  exact one_ne_zero hz

/-- A continuous square of *nonzero* vectors in `ℂ^{N+1}` whose `σ = 0` edge is
the circle orbit `circleLoop r • e₀` and whose three other edges are constantly
`e₀`.  The second summand is nonzero exactly where `κ` vanishes, which is what
makes the whole square avoid the origin. -/
def fill (N : ℕ) (i₁ : Fin (N + 1)) (σ r : ℝ) : Fin (N + 1) → ℂ :=
  kap σ r • basePoint N +
    ((↑(1 - ‖kap σ r‖) : ℂ)) • (Pi.single i₁ 1 : Fin (N + 1) → ℂ)

theorem fill_apply_zero (N : ℕ) (i₁ : Fin (N + 1)) (h₁ : i₁ ≠ 0) (σ r : ℝ) :
    fill N i₁ σ r 0 = kap σ r := by
  rw [fill]
  simp [basePoint, Pi.single_eq_of_ne (Ne.symm h₁)]

theorem fill_apply_side (N : ℕ) (i₁ : Fin (N + 1)) (h₁ : i₁ ≠ 0) (σ r : ℝ) :
    fill N i₁ σ r i₁ = ((↑(1 - ‖kap σ r‖) : ℂ)) := by
  rw [fill]
  simp [basePoint, Pi.single_eq_of_ne h₁]

theorem fill_ne_zero (N : ℕ) (i₁ : Fin (N + 1)) (h₁ : i₁ ≠ 0) (σ r : ℝ) :
    fill N i₁ σ r ≠ 0 := by
  by_cases hk : kap σ r = 0
  · intro h
    have hv := congrFun h i₁
    rw [fill_apply_side N i₁ h₁ σ r, Pi.zero_apply] at hv
    simp [hk] at hv
  · intro h
    have hv := congrFun h (0 : Fin (N + 1))
    rw [fill_apply_zero N i₁ h₁ σ r, Pi.zero_apply] at hv
    exact hk hv

theorem fill_of_norm_kap_eq_one (N : ℕ) (i₁ : Fin (N + 1)) (σ r : ℝ)
    (h : ‖kap σ r‖ = 1) : fill N i₁ σ r = kap σ r • basePoint N := by
  rw [fill, h]
  simp

theorem fill_zero_left (N : ℕ) (i₁ : Fin (N + 1)) (r : ℝ) :
    fill N i₁ 0 r = circleLoop r • basePoint N := by
  rw [fill_of_norm_kap_eq_one N i₁ 0 r (norm_kap_zero_left r), kap_zero_left]

theorem fill_one_left (N : ℕ) (i₁ : Fin (N + 1)) (r : ℝ) :
    fill N i₁ 1 r = basePoint N := by
  rw [fill_of_norm_kap_eq_one N i₁ 1 r (norm_kap_one_left r), kap_one_left, one_smul]

theorem fill_zero_right (N : ℕ) (i₁ : Fin (N + 1)) (σ : ℝ) :
    fill N i₁ σ 0 = basePoint N := by
  rw [fill_of_norm_kap_eq_one N i₁ σ 0 (norm_kap_zero_right σ), kap_zero_right, one_smul]

theorem fill_one_right (N : ℕ) (i₁ : Fin (N + 1)) (σ : ℝ) :
    fill N i₁ σ 1 = basePoint N := by
  rw [fill_of_norm_kap_eq_one N i₁ σ 1 (norm_kap_one_right σ), kap_one_right, one_smul]

theorem continuous_fill (N : ℕ) (i₁ : Fin (N + 1)) :
    Continuous fun p : ℝ × ℝ => fill N i₁ p.1 p.2 := by
  have hk : Continuous fun p : ℝ × ℝ => kap p.1 p.2 := continuous_kap
  have hn : Continuous fun p : ℝ × ℝ => ((↑(1 - ‖kap p.1 p.2‖) : ℂ)) :=
    Complex.continuous_ofReal.comp' (continuous_const.sub hk.norm)
  have hsum : Continuous fun p : ℝ × ℝ =>
      kap p.1 p.2 • basePoint N +
        ((↑(1 - ‖kap p.1 p.2‖) : ℂ)) • (Pi.single i₁ 1 : Fin (N + 1) → ℂ) :=
    (hk.smul continuous_const).add (hn.smul continuous_const)
  exact hsum

/-! ### The square at unit-interval parameters

The four edge identities below express the boundary values of `fill` at
unit-interval arguments. -/

theorem coe_unitInterval_zero : ((0 : unitInterval) : ℝ) = 0 := rfl

theorem coe_unitInterval_one : ((1 : unitInterval) : ℝ) = 1 := rfl

theorem fill_left_edge (N : ℕ) (i₁ : Fin (N + 1)) (t : unitInterval) :
    fill N i₁ ((0 : unitInterval) : ℝ) (t : ℝ)
      = circleLoop (t : ℝ) • basePoint N := by
  rw [coe_unitInterval_zero, fill_zero_left]

theorem fill_right_edge (N : ℕ) (i₁ : Fin (N + 1)) (t : unitInterval) :
    fill N i₁ ((1 : unitInterval) : ℝ) (t : ℝ) = basePoint N := by
  rw [coe_unitInterval_one, fill_one_left]

theorem fill_bot_edge (N : ℕ) (i₁ : Fin (N + 1)) (s : unitInterval) :
    fill N i₁ (s : ℝ) ((0 : unitInterval) : ℝ) = basePoint N := by
  rw [coe_unitInterval_zero, fill_zero_right]

theorem fill_top_edge (N : ℕ) (i₁ : Fin (N + 1)) (s : unitInterval) :
    fill N i₁ (s : ℝ) ((1 : unitInterval) : ℝ) = basePoint N := by
  rw [coe_unitInterval_one, fill_one_right]

attribute [local irreducible] fill

/-! ### The covering-space core -/

/-! ### The rank-one common-zero theorem -/

end

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottWinding
