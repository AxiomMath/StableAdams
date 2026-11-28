module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Atlas
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.LiftOver
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial complex schemes with terms locally of finite type

* `isLocallyNoetherian_of_lft`: if every term of a simplicial scheme `X` over `Spec ℂ` is locally
  of finite type over `ℂ`, then every term is locally noetherian
  (`LocallyOfFiniteType.isLocallyNoetherian`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace Generality

open StableAdams.AlgebraicPermutativeCategories LiftOver

variable (p : ℕ) [Fact p.Prime] (X : SimplicialObject (Over SpecC))
  (hL : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)

include hL in
/-- The terms of a simplicial complex scheme of finite type are locally noetherian. -/
theorem isLocallyNoetherian_of_lft (n : SimplexCategoryᵒᵖ) : IsLocallyNoetherian ((Xs X).obj n) := by
  induction n using Opposite.rec with
  | op n =>
    have := hL n.len
    exact LocallyOfFiniteType.isLocallyNoetherian (X.obj (op ⦋n.len⦌)).hom

variable (hC : ∀ q : ℕ, CompactSpace ((Xs X).obj (op ⦋q⦌)))
  (hA : ∀ (q : ℕ) (s : Finset ((Xs X).obj (op ⦋q⦌))),
    ∃ U : ((Xs X).obj (op ⦋q⦌)).Opens, IsAffineOpen U ∧ ∀ x ∈ s, x ∈ U)

end Generality

end StableAdams.EtaleHomotopyType
