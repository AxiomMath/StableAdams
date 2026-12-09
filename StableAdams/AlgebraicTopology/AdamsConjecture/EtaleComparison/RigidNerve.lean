module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.Functoriality
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.SpecContractible
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.RigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.ActionNerveQuasiProjective
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.LiftOver
public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.HomotopyInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.UnnormalizedDiagram
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.CechComparisonHypotheses
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.CechRow
public import StableAdams.AlgebraicTopology.Completion.ModPHomotopyInvariance
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The hypotheses of the completed comparison on the actual fixed-grade rigid paper models

For a graded permutative category `P` over `Spec ℂ` with good factors, every rank `n`, grading
`J : Fin n → ℕ` and rigid subset `S` (including `n = 0`, zero grades and `S = ∅`), the actual rigid
diagonal action nerve `rigN P J S` (the diagonal of `actSimp P J S`; for the three systems
`nEN J S`, `nSN J S`, `nDGL J S`) satisfies the hypotheses of `rhoShC_alphaC_of_artin_finT_AF`:

* finite type over `ℂ` in every degree: `rigN_lft` (from `lft_rigN`);
* quasi-compact and AF in every degree: `rigN_compact`, `rigN_AF` (from `paperSchemeHyp_diag`;
  `diagScheme P J S` is definitionally the underlying simplicial scheme of `rigN P J S`).

It has a point over the base in degree zero, the identity-chain basepoint `nervePt` (`rigN_pt`,
`rigN_nonempty`).

No quasi-compactness of any coproduct over gradings is used: each statement is for one fixed `J`, `S`.

For the literal completion `completionFunctor₀ p`:

* `coefficientProps_completion`: its coefficient properties `CoefficientProps`;
* `betaRaw_weq_completion`: the raw `β` is a weak equivalence, on any simplicial complex scheme.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial HomotopicalAlgebra MonoidalCategory

namespace StableAdams.EtaleHomotopyType

namespace RigidNerveEtaleComparison

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
  AnalyticMiddle LiftOver StableAdams.ArithmeticFractureSquare.Totalization StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover

set_option maxHeartbeats 4000000

variable {P : GradedPermCat (Over specC)} (hP : GoodFactors P) {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

include hP in
lemma rigN_lft (m : ℕ) : LocallyOfFiniteType ((rigN P J S).obj (op ⦋m⦌)).hom :=
  lft_rigN P hP J S (op ⦋m⦌)

include hP in
lemma rigN_compact (q : ℕ) : CompactSpace ((Xs (rigN P J S)).obj (op ⦋q⦌)) :=
  (paperSchemeHyp_diag rigidCechField_complex hP J S).2.1 q

include hP in
lemma rigN_AF (q : ℕ) (s : Finset ((Xs (rigN P J S)).obj (op ⦋q⦌))) :
    ∃ U : ((Xs (rigN P J S)).obj (op ⦋q⦌)).Opens, IsAffineOpen U ∧ ∀ x ∈ s, x ∈ U :=
  (paperSchemeHyp_diag rigidCechField_complex hP J S).2.2.1 q s

/-- The identity-chain basepoint of degree zero, as an object map from the unit. -/
def rigN_pt : 𝟙_ (Over specC) ⟶ (rigN P J S).obj (op ⦋0⦌) :=
  P.nervePt J (op ⦋0⦌) S 0

instance rigN_nonempty : Nonempty ((rigN P J S).obj (op ⦋0⦌)).left :=
  ⟨(rigN_pt J S).left (show (𝟙_ (Over specC)).left from (inferInstance : Nonempty specC).some)⟩

variable (p : ℕ) [Fact p.Prime]

/-! ### The literal completion -/

/-- The coefficient properties of the literal completion. -/
theorem coefficientProps_completion : CoefficientProps (completionFunctor₀ p) :=
  ⟨(StableAdams.ArithmeticFractureSquare.BKCoefficient.bk_completion_coefficient_props p).1,
    (StableAdams.ArithmeticFractureSquare.BKCoefficient.bk_completion_coefficient_props p).2.1,
    (StableAdams.ArithmeticFractureSquare.BKCoefficient.bk_completion_coefficient_props p).2.2⟩

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- `β` (raw form) is a weak equivalence for the literal completion, on any simplicial complex scheme. -/
theorem betaRaw_weq_completion (Xo : SimplicialObject (Over SpecC)) :
    WeakEquivalence (betaRaw (Ω := ℂ) (completionFunctor₀ p) Xo) :=
  @betaRaw_weq_of_pointwise ℂ _ (completionFunctor₀ p)
    (StableAdams.ArithmeticFractureSquare.BKCoefficient.completion₀_kanComplex p) Xo fun U =>
      (kq_weakEquivalence_iff _).2 (StableAdams.ArithmeticFractureSquare.BKCoefficient.completion₀_map_isWeakEquivalence p _
        (isWeak_singCechAug Xo U))

end RigidNerveEtaleComparison

end StableAdams.EtaleHomotopyType
