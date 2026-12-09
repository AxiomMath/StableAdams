module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.AnalyticPoints
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Objectwise analytic descent for the Theorem 8.4 τ-clause

Friedlander's proof of Theorem 8.4 (pp. 74–75) proves that `τ` is an isomorphism in pro-`H_*` from
two facts:

1. **objectwise**, for every hypercovering `U`, the natural map
   `η : Δ Sing (ΔU^{top}) ⟶ Δ Sing (X^{top})` is a weak homotopy equivalence. The source proves this
   through `π₁` (torsor descent), cohomology with local coefficients (Lemma 8.3 and
   local-homeomorphism descent) and the Whitehead theorem;
2. the canonical weak equivalence `Δ Sing (X.) ⟶ Sing (|X^{top}|)`.

This file states the descent input exactly: `AnalyticDescentWE X : Prop` is item 1 for the actual
analytic middle object, i.e. every component `analyticτh V : S_h(V) ⟶ diag Sing (X^{an})` is a weak
equivalence. It is a statement only.
-/

noncomputable section

universe u w₁ w₂

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial SSet

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open StableAdams.AlgebraicPermutativeCategories LiftOver

variable (X : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xs X).obj n)]
  (x₀ : SpecC ⟶ (Xs X).obj (op ⦋0⦌)) (hx₀ : x₀ ≫ (X.obj (op ⦋0⦌)).hom = 𝟙 _)

/-- **Objectwise analytic descent** for the actual middle object: every component
`analyticτh V : S_h(V) ⟶ diag Sing (X^{an})` is a weak equivalence. A statement only. -/
def AnalyticDescentWE : Prop :=
  ∀ V : SimplicialRigidHypercover ℂ (Xs X), StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((analyticτh ℂ X).app V)

variable {X x₀ hx₀}

variable (X x₀ hx₀)

variable {X x₀ hx₀}

end AnalyticMiddle

end StableAdams.EtaleHomotopyType
