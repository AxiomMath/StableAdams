module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.TensorPushout
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.EdgeExtension
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.Square
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.IntervalTensor
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.EndpointProjection
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Whole ordinary Γ-cylinder homotopy from a mapping square

The compatible square descends through the actual tensor pushout, with the base
fixed and the full interval retained. No derived comparison is asserted.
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

include ht₀ ht₁

private theorem cylinderSquare_condition :
    tensMapL (tensMapR B ends) interval ≫ gammaMappingSquare Ψ =
      tensMapL (endptGamma (𝟙 B) f) interval ≫ (tensEps B interval ≫ j) := by
  apply (cotEquiv (tensObj B twoPoints) interval C).injective
  apply gammaTwo_hom_ext
  intro e
  rw [← cotEquiv_natA, ← cotEquiv_natA]
  simp only [← Category.assoc, ← tensMapL_comp,
    gammaTwoInclusion_ends, gammaTwoInclusion_desc]
  apply congrArg (cotEquiv B interval C)
  cases e
  · simp only [Bool.false_eq_true, ite_false]
    rw [gammaMappingSquare_inner Ψ 0 j ht₀, tensMapL_id, Category.id_comp]
  · simp only [ite_true]
    rw [gammaMappingSquare_inner Ψ 1 (f ≫ j) ht₁, tensEps_natA, Category.assoc]

/-- The entire square is a Γ homotopy on the literal ordinary cylinder. -/
def gammaCylinderMappingSquare : tensObj (gammaCylinder (𝟙 B) f) interval ⟶ C :=
  gammaTensorPushoutDesc (tensMapR B ends) (endptGamma (𝟙 B) f) interval
    (gammaMappingSquare Ψ) (tensEps B interval ≫ j)
    (cylinderSquare_condition f j Ψ ht₀ ht₁)

/-- The homotopy fixes the entire actual Γ base at every interval parameter. -/
theorem gammaCylinderMappingSquare_base :
    tensMapL (gammaBase (𝟙 B) f) interval ≫
      gammaCylinderMappingSquare f j Ψ ht₀ ht₁ = tensEps B interval ≫ j :=
  gammaTensorPushoutDesc_inr _ _ _ _ _ _

/-- Its entire original interval tensor is exactly the supplied two-parameter square. -/
theorem gammaCylinderMappingSquare_interval :
    tensMapL (gammaHomotopy (𝟙 B) f) interval ≫
      gammaCylinderMappingSquare f j Ψ ht₀ ht₁ = gammaMappingSquare Ψ :=
  gammaTensorPushoutDesc_inl _ _ _ _ _ _

private theorem cylinderSquare_endpoint (e : Fin 2)
    (edge : SSet.Edge (X := mapC B C) (gammaMapVertex j) (gammaMapVertex (f ≫ j)))
    (he : squareOuterSide e ≫ Ψ = mapEquiv B interval C edge.edge) :
    gammaEndpoint (gammaCylinder (𝟙 B) f) e ≫ gammaCylinderMappingSquare f j Ψ ht₀ ht₁ =
      gammaEdgeExtension (𝟙 B) f j edge := by
  apply pushout.hom_ext
  · change gammaHomotopy (𝟙 B) f ≫ _ = gammaHomotopy (𝟙 B) f ≫ _
    rw [← Category.assoc, ← gammaEndpoint_natural, Category.assoc,
      gammaCylinderMappingSquare_interval, gammaMappingSquare_outer Ψ e edge.edge he]
    exact (gammaEdgeExtension_interval (𝟙 B) f j edge).symm
  · change gammaBase (𝟙 B) f ≫ _ = gammaBase (𝟙 B) f ≫ _
    rw [← Category.assoc, ← gammaEndpoint_natural, Category.assoc,
      gammaCylinderMappingSquare_base, ← Category.assoc, gammaEndpoint_projection,
      Category.id_comp]
    exact (gammaEdgeExtension_base (𝟙 B) f j edge).symm

include Ψ hs₀ in
/-- The initial outer endpoint is the original entire edge extension. -/
theorem gammaCylinderMappingSquare_zero :
    gammaEndpoint (gammaCylinder (𝟙 B) f) 0 ≫ gammaCylinderMappingSquare f j Ψ ht₀ ht₁ =
      gammaEdgeExtension (𝟙 B) f j edge₀ :=
  cylinderSquare_endpoint f j Ψ ht₀ ht₁ 0 edge₀ hs₀

include Ψ hs₁ in
/-- The final outer endpoint is the other original entire edge extension. -/
theorem gammaCylinderMappingSquare_one :
    gammaEndpoint (gammaCylinder (𝟙 B) f) 1 ≫ gammaCylinderMappingSquare f j Ψ ht₀ ht₁ =
      gammaEdgeExtension (𝟙 B) f j edge₁ :=
  cylinderSquare_endpoint f j Ψ ht₀ ht₁ 1 edge₁ hs₁

/-- Realization gives a jointly continuous homotopy on every ordinary-cylinder point. -/
def gammaCylinderMappingSquareReal : ContinuousMap.Homotopy
    (realizedSpectrumMap (GammaSpace.nablaMap (gammaEdgeExtension (𝟙 B) f j edge₀)))
    (realizedSpectrumMap (GammaSpace.nablaMap (gammaEdgeExtension (𝟙 B) f j edge₁))) where
  toContinuousMap := gammaIntervalEval (gammaCylinderMappingSquare f j Ψ ht₀ ht₁)
  map_zero_left x := by
    have h := gammaIntervalEval_endpoint (gammaCylinderMappingSquare f j Ψ ht₀ ht₁) 0 x
    simpa only [ContinuousMap.toFun_eq_coe, ite_true, gammaCylinderMappingSquare_zero f j edge₀ Ψ hs₀ ht₀ ht₁] using h
  map_one_left x := by
    have h := gammaIntervalEval_endpoint (gammaCylinderMappingSquare f j Ψ ht₀ ht₁) 1 x
    simpa only [ContinuousMap.toFun_eq_coe, show (1 : Fin 2) ≠ 0 from by decide, ite_false,
      gammaCylinderMappingSquare_one f j edge₁ Ψ hs₁ ht₀ ht₁] using h

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
