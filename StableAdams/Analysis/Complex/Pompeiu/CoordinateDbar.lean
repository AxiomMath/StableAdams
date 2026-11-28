module

public import StableAdams.Analysis.Complex.Pompeiu.CauchyTransform

@[expose] public section

/-!
# The Cauchy–Riemann operator on a coordinate slice

For `F : ℂⁿ → ℂ`, `dbarJ j F z = ∂F/∂z̄_j (z)` is the one-variable Cauchy–Riemann operator `dbar`
applied to the `j`-th coordinate slice `t ↦ F (update z j t)` at `z j`.
-/

noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped Convolution

namespace StableAdams.EtaleHomotopyType

namespace SCV

open Artin (cauchyT dbar dbarCLM kerC mulL)

variable {n : ℕ}

/-- `∂/∂z̄_j` on the `j`-th coordinate slice. -/
def dbarJ (j : Fin n) (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  dbar (fun t => F (update z j t)) (z j)

end SCV

end StableAdams.EtaleHomotopyType
