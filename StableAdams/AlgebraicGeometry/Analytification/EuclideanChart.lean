module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.Topology.Algebra.MvPolynomial
import StableAdams.Topology.Homotopy.StronglyLocallyContractible
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The complex points of the polynomial algebra

`polyPtHomeo n : AffPt (MvPolynomial (Fin n) ℂ) ≃ₜ (Fin n → ℂ)` sends a point `χ` to its values
`(χ xᵢ)ᵢ` on the variables; the inverse sends `z` to evaluation at `z`.
-/

noncomputable section

open CategoryTheory StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **The complex points of the polynomial algebra are `ℂⁿ`.** -/
def polyPtHomeo (n : ℕ) : AffPt (MvPolynomial (Fin n) ℂ) ≃ₜ (Fin n → ℂ) where
  toFun χ i := χ (MvPolynomial.X i)
  invFun z := MvPolynomial.aeval z
  left_inv χ := MvPolynomial.algHom_ext fun i => by simp
  right_inv z := by
    funext i
    simp
  continuous_toFun := continuous_pi fun i => AffPt.continuous_apply _
  continuous_invFun := by
    rw [AffPt.continuous_iff]
    intro p
    simpa [MvPolynomial.coe_aeval_eq_eval] using MvPolynomial.continuous_eval p

instance (n : ℕ) : StronglyLocallyContractibleSpace (AffPt (MvPolynomial (Fin n) ℂ)) :=
  Homeomorph.stronglyLocallyContractibleSpace' (polyPtHomeo n)

end Artin

end StableAdams.EtaleHomotopyType
