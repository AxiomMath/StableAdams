module

public import StableAdams.Topology.Homotopy.Cube.OpenBox.RetractionFormula

@[expose] public section

open scoped unitInterval Topology
open StableAdams.CubicalRelativeHomotopy.CubeHomotopyExtension StableAdams.CubicalRelativeHomotopy.OpenBoxRetractionFormula

namespace StableAdams.CubicalRelativeHomotopy.OpenBoxRetractionEstimates

structure ScalarLaws : Prop where
  z_bounds : ∀ (n : ℕ) (x : Q n) (i : Fin n), -1 ≤ z x i ∧ z x i ≤ 1
  radius_nonneg : ∀ (n : ℕ) (x : Q n), 0 ≤ radius x
  radius_le_one : ∀ (n : ℕ) (x : Q n), radius x ≤ 1
  radius_zero : ∀ x : Q 0, radius x = 0
  abs_le_radius : ∀ (n : ℕ) (x : Q n) (i : Fin n), |z x i| ≤ radius x
  positive_attained : ∀ (n : ℕ) (x : Q n), 0 < radius x → ∃ i, |z x i| = radius x
  denominator_lower : ∀ (n : ℕ) (p : Q n × I), (1 : ℝ) / 2 ≤ denominator p
  denominator_upper : ∀ (n : ℕ) (p : Q n × I), denominator p ≤ 1
  denominator_pos : ∀ (n : ℕ) (p : Q n × I), 0 < denominator p
  denominator_ne_zero : ∀ (n : ℕ) (p : Q n × I), denominator p ≠ 0
  abs_le_denominator : ∀ (n : ℕ) (p : Q n × I) (i : Fin n), |z p.1 i| ≤ denominator p
  space_bounds : ∀ (n : ℕ) (p : Q n × I) (i : Fin n), spaceValue p i ∈ Set.Icc 0 1
  time_bounds : ∀ (n : ℕ) (p : Q n × I),
    0 ≤ timeValue p ∧ timeValue p ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1
  radius_continuous : ∀ n : ℕ, Continuous (radius (n := n))
  denominator_continuous : ∀ n : ℕ, Continuous (denominator (n := n))
  space_continuous : ∀ (n : ℕ) (i : Fin n), Continuous (fun p : Q n × I ↦ spaceValue p i)
  time_continuous : ∀ n : ℕ, Continuous (timeValue (n := n))
  time_zero_dim : ∀ p : Q 0 × I, timeValue p = 0
  bottom_denominator : ∀ (n : ℕ) (x : Q n), denominator (x, (0 : I)) = 1
  side_denominator : ∀ (n : ℕ) (p : Q n × I),
    p.1 ∈ Cube.boundary (Fin n) → denominator p = 1
  range_alternative : ∀ (n : ℕ) (p : Q n × I),
    timeValue p = 0 ∨ ∃ i : Fin n, spaceValue p i = 0 ∨ spaceValue p i = 1

end StableAdams.CubicalRelativeHomotopy.OpenBoxRetractionEstimates
