module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.BaseChangeRigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.RigidNerve.ProperNormalizer
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.SingularRealizationEquivalence
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.Teichmuller.FiniteFieldRealizationZigzag

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The geometric input `RigGeom` holds for the `ℂ`-form sphere system

`RigGeom` asks that the analytic simplicial spaces of the rigid nerves of the `ℂ`-form sphere system
be CGWH and proper. These are `isCGWH_nSN` and `isProper_nSN`, since `nSN J S` is literally
`rigN fixedSN J S` (`rigGeom_SN`).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-- **The geometric input holds**: `isCGWH_nSN`, `isProper_nSN`. -/
theorem rigGeom_SN : RigGeom := fun J S => ⟨isCGWH_nSN J S, isProper_nSN J S⟩

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (e : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (diagF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (e' : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))

variable (eR₁ eR eR₃ : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR)) (n : ℕ) (I : Vec n)

end StableAdams.ArithmeticFractureSquare.PointNerve
