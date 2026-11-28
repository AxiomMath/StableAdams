module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.BoundaryHom
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.FundamentalGroup
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.ForwardTorus
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.SuspensionCollapseNaturality
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.CylinderEdge

@[expose] public section

/-!
# The original comparison and forward positive boundary

The ordered group trace is the actual replacement comparison. Forward boundary
transport uses its original positive suspension class, without target-edge inputs.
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
local notation "ι" => incl p E eP eS eE e₁ e₃
local notation "zy" => RealizationPiZero.vertex (K := X₁ p E eP eS eE e₁ e₃) y
local notation "ly" => loop p E eP eS eE e₁ e₃ y cy
variable {C D : GammaSpace.{1}} (g : D ⟶ D)
  (h : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ D)
  (hh : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h = h ≫ g)
  (k : D ⟶ C)
  (e : SSet.Edge (X := mapC D C) (gammaMapVertex k) (gammaMapVertex (g ≫ k)))
local notation "forward" => segalRankOneForwardTorus p E eP eS eE e₁ e₃ g h hh
local notation "δ" => GammaSpace.nablaMap (gammaCylinderMap h h (by simp) hh)
local notation "cmp" => endomorphismComparison f₀
local notation "vDy" => vertexStable D.nabla
  (((GammaSpace.nablaMap h).f 0).app (op ⦋0⦌) ((ι).app (op ⦋0⦌) y))


/-- The ordered trace group map equals the actual replacement comparison on every original class. -/
theorem segalRankOneOrderedTrace_compareHom :
    mappedTraceHom a₀
      (parallelCylinder (𝟙 R₀) (GammaSpace.nablaMap f₀))
      (compare p E eP eS eE e₁ e₃) zy =
        compareStableHom p E eP eS eE e₁ e₃ y := by
  apply MonoidHom.ext
  intro l
  obtain ⟨l⟩ := l
  induction l using Quotient.inductionOn with
  | h l =>
    rw [mappedTraceHom_loop, compareStableHom_loop]

local notation "Hb" => segalRankOneBoundaryHom p E eP eS eE e₁ e₃ y g h hh
local notation "Pb" => StableAdams.HomotopyCoequalizerBoundary.positiveBoundary R₀ (GammaSpace.nablaMap f₀)
local notation "Qh" => compareStableHom p E eP eS eE e₁ e₃ y

/-- Every forward boundary class is the degree-zero image of the original replacement boundary. -/
theorem segalRankOneBoundaryHom_forward
    (l : FundamentalGroup (Torus a₀) (ClosedMappingTorus.vertex a₀ zy)) :
    Multiplicative.toAdd (Hb l) =
      stableHomotopyGroupMap (GammaSpace.nablaMap h) 0 (Pb (Multiplicative.toAdd (Qh l))) := by
  unfold segalRankOneBoundaryHom
  rw [MonoidHom.comp_apply, segalRankOneOrderedTrace_compareHom]
  change segalPositiveBoundary g
    (stableHomotopyGroupMap δ 1 (stableHomotopyGroupMap cmp 1 (Multiplicative.toAdd (Qh l)))) = _
  rw [← ConcreteCategory.comp_apply,
    ConcreteCategory.congr_hom (segalPositiveBoundary_natural f₀ g h hh),
    ConcreteCategory.comp_apply]
  congr 1
  rw [← ConcreteCategory.comp_apply,
    ConcreteCategory.congr_hom (endomorphismComparison_positiveBoundary f₀)]

/-- The original positive loop has the literal forward image-vertex boundary, with no target edge. -/
theorem segalRankOneBoundaryHom_positiveLoop :
    Multiplicative.toAdd (Hb (FundamentalGroup.fromPath ⟦ly⟧)) = vDy := by
  rw [segalRankOneBoundaryHom_forward, compareStableHom_boundary]
  exact vertexStable_natural (GammaSpace.nablaMap h) ((ι).app (op ⦋0⦌) y)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
