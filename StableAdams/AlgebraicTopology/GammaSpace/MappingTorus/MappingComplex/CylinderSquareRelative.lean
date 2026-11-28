module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.CylinderSquareHomotopy
import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.RealizationNaturality
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.IntervalTensorProjection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative homotopy on the whole ordinary Γ-cylinder

A mapping square fixes the actual realized base and retains the complete
original interval family. Provenance: fracture-adams.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone
open scoped unitInterval Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open ClosedMappingTorus

variable {B C : GammaSpace.{u}} (f : B ⟶ B) (j : B ⟶ C)
  (edge₀ edge₁ : SSet.Edge (X := mapC B C)
    (gammaMapVertex j) (gammaMapVertex (f ≫ j)))
  (Ψ : interval ⊗ interval ⟶ mapC B C)
  (hs₀ : squareOuterSide 0 ≫ Ψ = mapEquiv B interval C edge₀.edge)
  (hs₁ : squareOuterSide 1 ≫ Ψ = mapEquiv B interval C edge₁.edge)
  (ht₀ : squareInnerSide 0 ≫ Ψ = mapEquiv B interval C (tensEps B interval ≫ j))
  (ht₁ : squareInnerSide 1 ≫ Ψ = mapEquiv B interval C (tensEps B interval ≫ (f ≫ j)))

/-- Every realized base point stays at its prescribed image throughout the homotopy. -/
theorem gammaCylinderMappingSquareReal_base (s : unitInterval)
    (x : |toSSet.obj (B.nabla.E 0)|) :
    gammaIntervalEval (gammaCylinderMappingSquare f j Ψ ht₀ ht₁)
      (s, realizedSpectrumMap (GammaSpace.nablaMap (gammaBase (𝟙 B) f)) x) =
      realizedSpectrumMap (GammaSpace.nablaMap j) x := by
  rw [← gammaIntervalEval_precomp, gammaCylinderMappingSquare_base,
    gammaIntervalEval_constant]

/-- The whole ordinary-cylinder homotopy is relative to the image of the actual base. -/
def gammaCylinderMappingSquareRel : ContinuousMap.HomotopyRel
    (realizedSpectrumMap (GammaSpace.nablaMap (gammaEdgeExtension (𝟙 B) f j edge₀)))
    (realizedSpectrumMap (GammaSpace.nablaMap (gammaEdgeExtension (𝟙 B) f j edge₁)))
    (Set.range (realizedSpectrumMap (GammaSpace.nablaMap (gammaBase (𝟙 B) f)))) where
  toHomotopy := gammaCylinderMappingSquareReal f j edge₀ edge₁ Ψ hs₀ hs₁ ht₀ ht₁
  prop' s z hz := by
    obtain ⟨x, rfl⟩ := hz
    change gammaIntervalEval (gammaCylinderMappingSquare f j Ψ ht₀ ht₁)
      (s, realizedSpectrumMap (GammaSpace.nablaMap (gammaBase (𝟙 B) f)) x) = _
    rw [gammaCylinderMappingSquareReal_base]
    change _ = ((realizedSpectrumMap (GammaSpace.nablaMap
      (gammaEdgeExtension (𝟙 B) f j edge₀))).comp
      (realizedSpectrumMap (GammaSpace.nablaMap (gammaBase (𝟙 B) f)))) x
    rw [← realizedSpectrumMap_comp]
    change _ = realizedSpectrumMap (nablaFunctor.map (gammaBase (𝟙 B) f) ≫
      nablaFunctor.map (gammaEdgeExtension (𝟙 B) f j edge₀)) x
    rw [← Functor.map_comp]
    exact congrArg (fun m => realizedSpectrumMap (GammaSpace.nablaMap m) x)
      (gammaEdgeExtension_base (𝟙 B) f j edge₀).symm

/-- Every cylinder point is evaluated through the actual descended full tensor map. -/
theorem gammaCylinderMappingSquareRel_apply (s : unitInterval)
    (z : |toSSet.obj ((gammaCylinder (𝟙 B) f).nabla.E 0)|) :
    ContinuousMap.toFun
      (gammaCylinderMappingSquareRel f j edge₀ edge₁ Ψ hs₀ hs₁ ht₀ ht₁).toContinuousMap (s, z) =
      gammaIntervalEval (gammaCylinderMappingSquare f j Ψ ht₀ ht₁) (s, z) := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
