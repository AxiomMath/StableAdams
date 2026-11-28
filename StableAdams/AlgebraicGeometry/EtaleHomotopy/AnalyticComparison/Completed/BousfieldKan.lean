module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.HomotopyLimit
public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.SingularCechModel
import StableAdams.AlgebraicTopology.Completion.ModPHomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The completed `β` for the Bousfield–Kan `𝔽_p`-completion

For a prime `p`, let `C = completionFunctor₀ p` be the literal Bousfield–Kan completion
`resolutionFunctor (simplicialMonad (ZMod p)) ⋙ Tot` on `SSet.{0}`
(`StableAdams.ArithmeticFractureSquare.BKCoefficient`). It has Kan values for
every input, including empty ones (`completion₀_kanComplex`), and preserves weak equivalences
(`completion₀_map_isWeakEquivalence`). These are the coefficient premises of `betaC_isWeak`.

* `betaC_bk`: for a simplicial scheme `X` over `Spec ℂ`, the completed `β : setC ⟶ singTargetC` is
  a weak equivalence.

This is the literal `ZMod p` functor on `SSet.{0}`; nothing is said about the `ULift` variant
`completionFunctor p`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
  MonoidalCategory

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open StableAdams.AlgebraicPermutativeCategories LiftOver HoLim SimplicialZigzag SimplicialRigidHypercover
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCoefficient

variable (p : ℕ) [Fact p.Prime]

section general

variable (X : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

omit [∀ n, IsLocallyNoetherian ((Xs X).obj n)] in
/-- **The completed `β` for the BK completion is a weak equivalence.** -/
theorem betaC_bk : SSetW.IsWeakEquivalence (SimplicialRigidCover.betaC ℂ (completionFunctor₀ p) X) :=
  betaC_isWeak X (completion₀_kanComplex p) (fun f hf => completion₀_map_isWeakEquivalence p f hf)

end general

end AnalyticMiddle

end StableAdams.EtaleHomotopyType
