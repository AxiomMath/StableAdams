module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.MappedLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.Loop
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.CylinderNaturality
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.SuspensionCollapse
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.WindingPairHom
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Geometric coordinates of the original group observation

The first coordinate is actual target descent on the original quotient torus.
The second is the positive spectral boundary and is independent of target edges.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.MappingTorusLoopClass StableAdams.SuspensionSpectrumHomEquiv StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.FreeSequentialSpectra StableAdams.SequentialMappingCone.OrderedStableSuspension
open scoped unitInterval Topology.Homotopy
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open RankOneFractureZero ClosedMappingTorus SegalInterval

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
local notation "a₀" => realizedEnd (f₁ p E eP eS eE e₁ e₃)

variable (x y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  (cx : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) x) x)
  (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)
local notation "B₀" => GradedGamma.E (base p E eP eS eE e₁ e₃)
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "zy" => RealizationPiZero.vertex (K := X₁ p E eP eS eE e₁ e₃) y
variable {C D : GammaSpace.{1}} (g : D ⟶ D)
  (h : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ D)
  (hh : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h = h ≫ g)
  (k : D ⟶ C)
  (e : SSet.Edge (X := mapC D C) (gammaMapVertex k) (gammaMapVertex (g ≫ k)))
local notation "δ" => GammaSpace.nablaMap (gammaCylinderMap h h (by simp) hh)
local notation "cmp" => endomorphismComparison f₀

/-- The actual positive boundary group map, with no target map or enriched edge input. -/
def segalRankOneBoundaryHom :
    FundamentalGroup (Torus a₀) (ClosedMappingTorus.vertex a₀ zy) →*
      Multiplicative (D.nabla.stableHomotopyGroup 0) :=
  ((segalPositiveBoundary g).hom.comp
    ((stableHomotopyGroupMap δ 1).hom.comp (stableHomotopyGroupMap cmp 1).hom)).toMultiplicative.comp
      (mappedTraceHom a₀
        (parallelCylinder (𝟙 R₀) (GammaSpace.nablaMap f₀))
        (compare p E eP eS eE e₁ e₃) zy)

local notation "H" => segalRankOneWindingPairHom p E eP eS eE e₁ e₃ y g h hh k e

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
