module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SuspensionSpectrum.ComponentClass
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.Realization
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ClosingEdge
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.BoundaryComparison

@[expose] public section

/-!
# Actual fixed image vertices and forward boundary transport

The original closing simplex proves that its image vertex is fixed by the actual
Adams map. Whole boundary homomorphisms transport along compatible forward spans.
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

variable (x y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  (cx : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) x) x)
  (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)
local notation "B₀" => GradedGamma.E (base p E eP eS eE e₁ e₃)
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "ι" => incl p E eP eS eE e₁ e₃
variable {C D : GammaSpace.{1}} (g : D ⟶ D)
  (h : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ D)
  (hh : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h = h ≫ g)
  (k : D ⟶ C)
  (e : SSet.Edge (X := mapC D C) (gammaMapVertex k) (gammaMapVertex (g ≫ k)))
local notation "ag" => realizedEnd (toSSet.map ((GammaSpace.nablaMap g).f 0))
local notation "vDy" => vertexStable D.nabla
  (((GammaSpace.nablaMap h).f 0).app (op ⦋0⦌) ((ι).app (op ⦋0⦌) y))



include cy in
/-- The actual included original vertex is Adams-fixed in the ordered degree-zero group. -/
theorem segalRankOneIncludedVertex_fixed :
    stableHomotopyGroupMap (GammaSpace.nablaMap f₀) 0
      (vertexStable R₀ ((ι).app (op ⦋0⦌) y)) =
        vertexStable R₀ ((ι).app (op ⦋0⦌) y) := by
  rw [vertexStable_natural]
  exact congrArg (componentStable R₀)
    (SSet.π₀.sound (RankOneFractureTrace.closing p E eP eS eE e₁ e₃ y cy))

include cy hh in
/-- Forward equivariance and the actual closing simplex fix the literal image vertex. -/
theorem segalRankOneForwardImageVertex_fixed :
    stableHomotopyGroupMap (GammaSpace.nablaMap g) 0 vDy = vDy := by
  rw [← vertexStable_natural]
  have hm := congrArg (fun m => stableHomotopyGroupMap (nablaFunctor.map m) 0) hh
  rw [Functor.map_comp, Functor.map_comp, stableHomotopyGroupMap_comp, stableHomotopyGroupMap_comp] at hm
  change stableHomotopyGroupMap (GammaSpace.nablaMap g) 0
    (stableHomotopyGroupMap (GammaSpace.nablaMap h) 0 (vertexStable R₀ ((ι).app (op ⦋0⦌) y))) = _
  change stableHomotopyGroupMap (GammaSpace.nablaMap f₀) 0 ≫ stableHomotopyGroupMap (GammaSpace.nablaMap h) 0 =
    stableHomotopyGroupMap (GammaSpace.nablaMap h) 0 ≫ stableHomotopyGroupMap (GammaSpace.nablaMap g) 0 at hm
  exact (ConcreteCategory.congr_hom hm
    (vertexStable R₀ ((ι).app (op ⦋0⦌) y))).symm.trans
      (congrArg (fun v => stableHomotopyGroupMap (GammaSpace.nablaMap h) 0 v)
        (segalRankOneIncludedVertex_fixed p E eP eS eE e₁ e₃ y cy))

variable {D' : GammaSpace.{1}} (g' : D' ⟶ D')
  (h' : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ D')
  (hh' : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h' = h' ≫ g')
  (i : D ⟶ D') (hi : h ≫ i = h')

include hi

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
