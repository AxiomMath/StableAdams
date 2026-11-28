module

public import StableAdams.Topology.Homotopy.Cube.OpenBox.RetractionDefs

@[expose] public section

open scoped unitInterval Topology
open StableAdams.CubicalRelativeHomotopy.CubeHomotopyExtension

noncomputable section
namespace StableAdams.CubicalRelativeHomotopy.OpenBoxRetractionFormula

def z {n : ℕ} (x : Q n) (i : Fin n) : ℝ := 2 * (x i : ℝ) - 1

def radiusTerm {n : ℕ} (x : Q n) : Option (Fin n) → ℝ
  | none => 0
  | some i => |z x i|

def radius {n : ℕ} (x : Q n) : ℝ :=
  (Finset.univ : Finset (Option (Fin n))).sup' Finset.univ_nonempty (radiusTerm x)

def denominator {n : ℕ} (p : Q n × I) : ℝ := max (radius p.1) (1 - (p.2 : ℝ) / 2)

def spaceValue {n : ℕ} (p : Q n × I) (i : Fin n) : ℝ :=
  (1 + z p.1 i / denominator p) / 2

def timeValue {n : ℕ} (p : Q n × I) : ℝ := 2 + ((p.2 : ℝ) - 2) / denominator p

end StableAdams.CubicalRelativeHomotopy.OpenBoxRetractionFormula
