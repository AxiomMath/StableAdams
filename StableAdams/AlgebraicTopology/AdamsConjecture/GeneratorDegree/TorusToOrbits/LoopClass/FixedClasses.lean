module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.QuotientCoordinates
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fixed classes of the original Segal trace

The original quotient trace has canonical cyclic image. Its fixed-class map and
its distinguished quotient vertex commute with compatible forward spans.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.MappingTorusLoopClass StableAdams.SuspensionSpectrumHomEquiv StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerBoundary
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
variable (y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  {D : GammaSpace.{1}} (g : D ⟶ D)
  (h : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ D)
  (hh : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h = h ≫ g)
local notation "a₀" => realizedEnd (f₁ p E eP eS eE e₁ e₃)
local notation "zy" => RealizationPiZero.vertex (K := X₁ p E eP eS eE e₁ e₃) y
local notation "fg" => GammaSpace.nablaMap g
local notation "Hq" => segalRankOneBoundaryQuotientHom p E eP eS eE e₁ e₃ y g h hh

/-- The original boundary homomorphism valued in its actual fixed subgroup. -/
def segalRankOneFixedBoundaryHom :
    FundamentalGroup (Torus a₀) (ClosedMappingTorus.vertex a₀ zy) →*
      Multiplicative (fixedStableZero D.nabla fg) :=
  (boundaryBaseQuotientEquiv D.nabla fg).toAddMonoidHom.toMultiplicative.comp Hq

local notation "Hf" => segalRankOneFixedBoundaryHom p E eP eS eE e₁ e₃ y g h hh

variable (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)
local notation "vf" => segalRankOneFixedVertex p E eP eS eE e₁ e₃ y cy g h hh

/-- The original positive closed loop has the literal fixed vertex as value. -/
theorem segalRankOneFixedBoundaryHom_positiveLoop :
    Multiplicative.toAdd (Hf (FundamentalGroup.fromPath
      ⟦loop p E eP eS eE e₁ e₃ y cy⟧)) = vf := by
  change boundaryBaseQuotientEquiv D.nabla fg
    (Multiplicative.toAdd (Hq (FundamentalGroup.fromPath
      ⟦loop p E eP eS eE e₁ e₃ y cy⟧))) = vf
  rw [segalRankOneBoundaryQuotientHom_positiveLoop, segalRankOneQuotientVertex_boundary]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
