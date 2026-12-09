module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.OrdinaryCylinderFundamentalGroup
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.IntervalTensor
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.CylinderTriangles
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.UniversalEdge
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Whole ordinary-cylinder triangles on the original rank-one route

The actual forward Γ-cylinder map pulls the entire triangle homotopy back to
 the original ordinary cylinder. Its ordinary-torus restriction is the original
 two-parameter family, with the actual base and full interval retained.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.MappingTorusLoopClass StableAdams.SuspensionSpectrumHomEquiv StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.FreeSequentialSpectra
open scoped unitInterval Topology.Homotopy
noncomputable section
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open RankOneFractureZero ClosedMappingTorus SegalInterval

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "B₀" => GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃)
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "a₀" => realizedEnd (f₁ p E eP eS eE e₁ e₃)
local notation "ι" => incl p E eP eS eE e₁ e₃
local notation "M" => segalOriginalOrdinaryCompare p E eP eS eE e₁ e₃

/-- The original comparison retains every actual included base point. -/
theorem segalOriginalOrdinaryCompare_vertex
    (x : |X₁ p E eP eS eE e₁ e₃|) :
    M (ClosedMappingTorus.vertex a₀ x) =
      realizedSpectrumMap (GammaSpace.nablaMap (gammaBase (𝟙 B₀) f₀))
        ((SSet.toTop.map ι).hom x) := by
  change realizedSpectrumMap (endomorphismComparison f₀)
    (spectrumVertex (GammaSpace.nablaMap f₀) ((SSet.toTop.map ι).hom x)) = _
  exact spectrumCocone_vertex (GammaSpace.nablaMap f₀)
    (GammaSpace.nablaMap (gammaBase (𝟙 B₀) f₀)) (endomorphismComparison f₀)
    (endomorphismComparison_base f₀) _

/-- The original comparison retains the whole tensor interval, with its ordered parameter. -/
theorem segalOriginalOrdinaryCompare_cylinder (t : unitInterval)
    (x : |X₁ p E eP eS eE e₁ e₃|) :
    M (cylinder a₀ (t, x)) =
      realizedSpectrumMap (GammaSpace.nablaMap (gammaHomotopy (𝟙 B₀) f₀))
        (gammaIntervalReal B₀ (t, (SSet.toTop.map ι).hom x)) := by
  change realizedSpectrumMap (endomorphismComparison f₀)
    (spectrumCylinder (GammaSpace.nablaMap f₀) (t, (SSet.toTop.map ι).hom x)) = _
  rw [← segalUniversalEdgeHomotopy_apply]
  have he := gammaIntervalEval_segal f₀ (gammaBase (𝟙 B₀) f₀)
    (gammaEndomorphismEdge f₀).edge (gammaEdge_endpoint (gammaEndomorphismEdge f₀) false)
    (gammaEdge_endpoint (gammaEndomorphismEdge f₀) true)
  exact (ContinuousMap.congr_fun he (t, (SSet.toTop.map ι).hom x)).symm

variable {C D : GammaSpace.{1}} (g : D ⟶ D)
  (h : GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃) ⟶ D)
  (hh : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h = h ≫ g) (k : D ⟶ C)
  (edge₀ edge₁ : SSet.Edge (X := mapC D C)
    (gammaMapVertex k) (gammaMapVertex (g ≫ k)))
  (α β : (mapC D C).obj (op ⦋2⦌))
  (hd : (mapC D C).δ (1 : Fin 3) α = (mapC D C).δ 1 β)
  (hs₀ : (mapC D C).δ (2 : Fin 3) β = edge₀.edge)
  (hs₁ : (mapC D C).δ (0 : Fin 3) α = edge₁.edge)
  (ht₀ : (mapC D C).δ (2 : Fin 3) α = tensEps D interval ≫ k)
  (ht₁ : (mapC D C).δ (0 : Fin 3) β = tensEps D interval ≫ (g ≫ k))

local notation "H" => gammaCylinderTrianglesRel g k edge₀ edge₁ α β hd hs₀ hs₁ ht₀ ht₁

include α β hd hs₀ hs₁ ht₀ ht₁

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
