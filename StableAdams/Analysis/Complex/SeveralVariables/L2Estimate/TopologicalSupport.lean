module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.ComplexHessian
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Topological supports

* `tsupport_subset_of_vanish`: a function vanishing off a closed set `K` has topological support
  in `K`;
* `tsupport_phC`: `phC η` and `η` have the same topological support.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace L2

open SCV

variable {n : ℕ}

lemma tsupport_subset_of_vanish {E : Type*} [Zero E] {F : (Fin n → ℂ) → E}
    {K : Set (Fin n → ℂ)} (hK : IsClosed K) (h : ∀ z ∉ K, F z = 0) : tsupport F ⊆ K :=
  closure_minimal (fun z hz => by_contra fun hzK => hz (h z hzK)) hK

lemma tsupport_phC (η : (Fin n → ℂ) → ℝ) : tsupport (phC η) = tsupport η := by
  have : support (phC η) = support η := by ext z; simp [phC]
  simp only [tsupport, this]

end L2

end StableAdams.EtaleHomotopyType
