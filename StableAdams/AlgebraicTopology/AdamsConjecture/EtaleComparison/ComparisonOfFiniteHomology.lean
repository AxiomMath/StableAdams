module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.RigidNerve.ProperGL
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.SingularCechModel
public import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.HomologyDuality
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.RigidNerve
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.EffacementBounded
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.ComparisonOfFiniteType
public import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The analytic finite-homology input in its exact form

`SingXFiniteSupplier p` is the exact type of
`StableAdams.AnalyticFiniteHomology.finite_singX p`:
for every simplicial `ℂ`-scheme with levelwise locally finite type and quasi-compact terms, every
`H_n(singX ptFunctor X; 𝔽_p)` is finite-dimensional. The term
`fun X hL hC n => StableAdams.AnalyticFiniteHomology.finite_singX p X hL hC n` inhabits this proposition.
It is used here as a hypothesis, not proved.

* `singXFin_of_supplier`, `singXFin_rigN`: its instances on AF terms and on the paper models;
* paper models: `rhoShC_alphaC_of_killing_supplier_{nEN,nSN,nDGL}`.

Given it, the only remaining premise on the paper models is killing at `p`
(`∀ N, Pi0.HigherKillingLe p N`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.AlgebraicPermutativeCategories AnalyticMiddle LiftOver SimplicialZigzag HoLim StableAdams.ArithmeticFractureSquare.Totalization
 Generality Completion Pi0

variable (p : ℕ) [Fact p.Prime]

/-- **The exact type of the analytic finite-homology theorem `finite_singX`.** -/
def SingXFiniteSupplier : Prop :=
  ∀ (X : SimplicialObject (Over SpecC)) (_ : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)
    (_ : ∀ m : ℕ, CompactSpace (X.obj (op ⦋m⦌)).left) (n : ℕ),
    FiniteDimensional (ZMod p) (HH (ZMod p) (singX ptFunctor (X := X)) n)

variable {p}

/-- The finiteness on quasi-compact locally finite-type terms. -/
theorem singXFin_of_supplier (hS : SingXFiniteSupplier p) (X : SimplicialObject (Over SpecC))
    (hL : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)
    (hC : ∀ q : ℕ, CompactSpace ((Xs X).obj (op ⦋q⦌))) (n : ℕ) :
    FiniteDimensional (ZMod p) (HH (ZMod p) (singX ptFunctor X) n) :=
  hS X hL hC n

section paper

open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma RigidNerveEtaleComparison

variable {P : GradedPermCat (Over specC)} (hP : GoodFactors P) {n : ℕ} (J : Fin n → ℕ)
  (S : Finset (Fin n))

include hP in
/-- The finiteness on the paper models `rigN P J S`. -/
theorem singXFin_rigN (hS : SingXFiniteSupplier p) (m : ℕ) :
    FiniteDimensional (ZMod p) (HH (ZMod p) (singX ptFunctor (rigN P J S)) m) :=
  singXFin_of_supplier hS (rigN P J S) (rigN_lft hP J S) (rigN_compact hP J S) m

theorem rhoShC_alphaC_of_killing_supplier_nEN (hS : SingXFiniteSupplier p)
    (hK : ∀ N, HigherKillingLe p N) :
    letI := isLocallyNoetherian_of_lft (nEN J S) (rigN_lft goodFactors_EN J S)
    SSetW.IsWeakEquivalence (rhoShC (nEN J S) (completionFunctor₀ p)) ∧
      SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) (nEN J S)) :=
  rhoShC_alphaC_of_killing_finT_nEN J S p hK (singXFin_rigN goodFactors_EN J S hS)

theorem rhoShC_alphaC_of_killing_supplier_nSN (hS : SingXFiniteSupplier p)
    (hK : ∀ N, HigherKillingLe p N) :
    letI := isLocallyNoetherian_of_lft (nSN J S) (rigN_lft goodFactors_SN J S)
    SSetW.IsWeakEquivalence (rhoShC (nSN J S) (completionFunctor₀ p)) ∧
      SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) (nSN J S)) :=
  rhoShC_alphaC_of_killing_finT_nSN J S p hK (singXFin_rigN goodFactors_SN J S hS)

theorem rhoShC_alphaC_of_killing_supplier_nDGL (hS : SingXFiniteSupplier p)
    (hK : ∀ N, HigherKillingLe p N) :
    letI := isLocallyNoetherian_of_lft (nDGL J S) (rigN_lft goodFactors_DGL J S)
    SSetW.IsWeakEquivalence (rhoShC (nDGL J S) (completionFunctor₀ p)) ∧
      SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) (nDGL J S)) :=
  rhoShC_alphaC_of_killing_finT_nDGL J S p hK (singXFin_rigN goodFactors_DGL J S hS)

end paper

end HolimTot

end StableAdams.EtaleHomotopyType
