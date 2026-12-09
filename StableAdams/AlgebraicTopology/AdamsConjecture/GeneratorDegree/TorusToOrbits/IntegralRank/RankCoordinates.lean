module

public import Mathlib.Basic.Complex.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.FixedSubgroupEquiv
public import StableAdams.AlgebraicTopology.GammaSpace.Graded.IntegerRank
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rank coordinates on the actual original Adams classes

The rank-one vertex splits integral rank on the original stable group. Under
an actual forward rank triangle, the fixed vertex and positive cylinder trace
give corresponding rank coordinates. Their rank-zero summands remain explicit.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.SuspensionSpectrumHomEquiv StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerBoundary
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open RankOneFractureZero SegalIntegralGrading SegalIntegerRank SegalInterval

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
local notation "r₀" => segalOriginalRank p E eP eS eE e₁ e₃

section Forward
variable {D : GammaSpace.{1}} (g : D ⟶ D)
  (h : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ D)
  (hh : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h = h ≫ g)
  (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)
  (j : D ⟶ integerGamma.{1})
  (hj : h ≫ j = segalOriginalIntegerGrade p E eP eS eE e₁ e₃)
local notation "F₀" => fixedStableZero D.nabla (GammaSpace.nablaMap g)
local notation "C" => parallelCylinder (𝟙 D.nabla) (GammaSpace.nablaMap g)

/-- Integral coefficient rank restricted to the literal forward fixed subgroup. -/
def segalRankOneFixedRank : F₀ →+ ℤ :=
  integerRank.toAddMonoidHom.comp
    ((stableHomotopyGroupMap (GammaSpace.nablaMap j) 0).hom.comp (F₀).subtype)

end Forward
end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
