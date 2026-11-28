module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.HomotopyGroup
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular counit of the sphere fibre on homotopy groups

For the actual fibre `F = |ULift Sing ∏_t V_t|` of `E(I, S) → E(I, ∅)` (`V_t = 𝕊^{i_t}` for `t ∈ S`,
the basepoint otherwise; zero ranks and the empty product included), `bijective_pi_fibCounit` shows
that the actual singular counit `fibCounit : F → ∏_t V_t` induces bijections
`π_k F ≅ π_k(∏_t V_t)` in every degree `k`.
-/

open CategoryTheory StableAdams.ConnectiveComplexKTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.ArithmeticFractureSquare.SphereDegree
  StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.Serre

open scoped Topology TensorProduct

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable (n : ℕ) (I : Fin n → ℕ) (S : Finset (Fin n))

/-- **The fibre and the product of spheres, degreewise**: the actual singular counit `F → ∏_t V_t` induces
bijections `π_k(F, ∗) ≅ π_k(∏_t V_t, ∞)` in every degree. -/
theorem bijective_pi_fibCounit (k : ℕ) :
    Function.Bijective (HomotopyGroup.map (N := Fin k) (fibCounit n I S) (fibCounit_base n I S)) :=
  bijective_map_of_bijective_sffc01 _ _ ((isCubicalWeakEquivalence_fibCounit n I S).2.2 k _)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
