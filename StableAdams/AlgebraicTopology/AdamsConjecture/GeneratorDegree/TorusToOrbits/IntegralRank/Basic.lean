module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.IntegralImage
public import StableAdams.AlgebraicTopology.GammaSpace.Graded.IntegerRank
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral detection of the original rank-one stable trace

The actual integer coefficient spectrum detects the rank-one stable class
with integral value one. Along a compatible forward rank triangle it detects
the positive cylinder trace and rules out every nonzero integer relation.
The identity span on the original Adams object supplies such a triangle.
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
local notation "G" => base p E eP eS eE e₁ e₃
local notation "B₀" => GradedGamma.E G
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀

/-- Integral rank on the actual original Segal spectrum, not its localization. -/
def segalOriginalRank : (R₀).stableHomotopyGroup 0 →+ ℤ := gradingRank G

/-- The original sectioned Adams map preserves integral rank on actual stable π₀. -/
theorem segalOriginalRank_adams :
    (segalOriginalRank p E eP eS eE e₁ e₃).comp
      (stableHomotopyGroupMap (GammaSpace.nablaMap f₀) 0).hom =
        segalOriginalRank p E eP eS eE e₁ e₃ :=
  gradingRank_natural (adams p E eP eS eE e₁ e₃)

section Forward
variable (y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  {D : GammaSpace.{1}} (g : D ⟶ D)
  (h : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ D)
  (hh : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h = h ≫ g)
  (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)
  (j : D ⟶ integerGamma.{1})
  (hj : h ≫ j = segalOriginalIntegerGrade p E eP eS eE e₁ e₃)
local notation "t₀" => segalRankOneStableTraceClass p E eP eS eE e₁ e₃ y g h hh cy
local notation "CylD" => parallelCylinder (𝟙 D.nabla) (GammaSpace.nablaMap g)

/-- Integral rank after the actual positive boundary detects the cylinder trace. -/
def segalRankOneCylinderRank : (CylD).stableHomotopyGroup 1 →+ ℤ :=
  integerRank.toAddMonoidHom.comp
    ((stableHomotopyGroupMap (GammaSpace.nablaMap j) 0).hom.comp
      (positiveBoundary D.nabla (GammaSpace.nablaMap g)).hom)

include hj in
/-- The literal positive closed-loop class has cylinder rank one. -/
theorem segalRankOneCylinderRank_one :
    segalRankOneCylinderRank g j t₀ = 1 := by
  change integerRank (stableHomotopyGroupMap (GammaSpace.nablaMap j) 0
    (positiveBoundary D.nabla (GammaSpace.nablaMap g) t₀)) = 1
  rw [segalRankOnePositiveBoundaryIntegerImage p E eP eS eE e₁ e₃ y g h hh cy j hj,
    integerRank_vertex]
  rfl

end Forward

/-- The identity span on the original Adams object has an actual integral rank triangle. -/
theorem segalOriginalIdentityRankTriangle :
    𝟙 B₀ ≫ segalOriginalIntegerGrade p E eP eS eE e₁ e₃ =
      segalOriginalIntegerGrade p E eP eS eE e₁ e₃ := Category.id_comp _

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
