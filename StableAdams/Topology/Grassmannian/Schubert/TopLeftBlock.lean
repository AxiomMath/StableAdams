module

public import StableAdams.Topology.Grassmannian.Schubert.LinearAlgebra
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Tactic.Measurability.Init
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuity of the top-left block

`continuous_tl`: the top-left `N × N` block `tl : Mat (N + 1) → Mat N` is continuous.
-/

noncomputable section

open Matrix Metric Set Topology StableAdams.ConnectiveComplexKTheory.KGeom unitInterval

namespace StableAdams.SectionedFibrationClassification.Schubert

local notation "Mat" N => Matrix (Fin N) (Fin N) ℂ

theorem continuous_tl {N : ℕ} : Continuous (tl : (Mat (N + 1)) → Mat N) :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_id.matrix_elem _ _

end StableAdams.SectionedFibrationClassification.Schubert
