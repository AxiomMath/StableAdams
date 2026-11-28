module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.HypercoverLeg
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.FiniteType
public import StableAdams.AlgebraicGeometry.Analytification.ResidueFieldEmbedding
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.EtaleAcyclic.FiniteSubsetsAffine
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Proposition 8.2 for quasi-compact AF terms

For `X` with terms locally of finite type, quasi-compact, with every finite set of points in an
affine open (AF), Proposition 8.2 holds: `IsIso (natMap τPro)` (`isIso_natMap_τPro_AF`, from
`isIso_natMap_τPro` through `hres_of_lft` and `truncCechRefine_of_finiteAffine`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.AlgebraicPermutativeCategories LiftOver SimplicialZigzag HoLim
 Generality

section AF

variable (X : SimplicialObject (Over SpecC)) (hL : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)
  (hC : ∀ q : ℕ, CompactSpace ((Xs X).obj (op ⦋q⦌)))
  (hA : ∀ (q : ℕ) (s : Finset ((Xs X).obj (op ⦋q⦌))),
    ∃ U : ((Xs X).obj (op ⦋q⦌)).Opens, IsAffineOpen U ∧ ∀ x ∈ s, x ∈ U)
  (p : ℕ) [Fact p.Prime]

include hC hA in
/-- **Proposition 8.2 for quasi-compact AF terms.** -/
theorem isIso_natMap_τPro_AF :
    letI := isLocallyNoetherian_of_lft X hL
    IsIso (Pro.natMap (SimplicialZigzag.τPro ℂ (Xs X))) := by
  let := isLocallyNoetherian_of_lft X hL
  have hres : ∀ (q : ℕ) (z : (Xs X).obj (op ⦋q⦌)),
      Nonempty (((Xs X).obj (op ⦋q⦌)).residueField z ⟶ CommRingCat.of ℂ) :=
    fun q => by have := hL q; exact hres_of_lft (X.obj (op ⦋q⦌))
  have hT : ∀ n q : ℕ, q ≤ n → TruncCechRefine ℂ ((Xs X).obj (op ⦋q⦌)) n := fun n q _ => by
    have := hC q
    exact truncCechRefine_of_finiteAffine (hA q) (hres q) n
  exact isIso_natMap_τPro ℂ (Xs X) hres hT

variable [Nonempty (X.obj (op ⦋0⦌)).left]

end AF

end HolimTot

end StableAdams.EtaleHomotopyType
