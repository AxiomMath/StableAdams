module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Boundary.Naturality
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.InvariantExtension
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Positive collapse of the actual spectrified Γ cylinder

The bound ordinary pushout span constructs the positive suspension collapse.
Its base is zero and its whole interval keeps the retained positive orientation.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open StableAdams.SequentialMappingCone.OrderedStableSuspension StableAdams.HomotopyCoequalizerBoundary
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

variable {B C : GammaSpace.{u}} (a b : B ⟶ C)

/-- Positive collapse constructed from the actual spectrified Γ pushout cocone. -/
def segalPositiveCollapse : (gammaCylinder a b).nabla ⟶ suspension B.nabla :=
  (nabla_parallelSpan_isPushout a b).desc
    (Spectrum.toZero C.nabla ≫ Spectrum.fromZero (suspension B.nabla))
    (positiveInterval B.nabla) (collapse_condition (GammaSpace.nablaMap a) (GammaSpace.nablaMap b))

/-- The original Γ base maps to the pointed zero of the ordered suspension. -/
theorem segalPositiveCollapse_base :
    GammaSpace.nablaMap (gammaBase a b) ≫ segalPositiveCollapse a b =
      Spectrum.toZero C.nabla ≫ Spectrum.fromZero (suspension B.nabla) :=
  (nabla_parallelSpan_isPushout a b).inl_desc _ _ _

/-- The entire Γ interval maps to the retained positive spectral interval. -/
theorem segalPositiveCollapse_interval :
    (nablaTensInv B interval ≫ GammaSpace.nablaMap (gammaHomotopy a b)) ≫
      segalPositiveCollapse a b = positiveInterval B.nabla :=
  (nabla_parallelSpan_isPushout a b).inr_desc _ _ _

/-- Both bound span legs identify the new collapse with the original spectral collapse. -/
theorem comparison_positiveCollapse :
    comparison a b ≫ segalPositiveCollapse a b =
      StableAdams.FreeSequentialSpectra.collapse (GammaSpace.nablaMap a) (GammaSpace.nablaMap b) := by
  apply pushout.hom_ext
  · exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ segalPositiveCollapse a b) (comparison_base a b))).trans
      ((segalPositiveCollapse_base a b).trans (base_collapse _ _).symm)
  · exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ segalPositiveCollapse a b) (comparison_interval a b))).trans
      ((segalPositiveCollapse_interval a b).trans (homotopy_collapse _ _).symm)

variable (f : B ⟶ B)

/-- The identity-endpoint comparison also preserves the full positive collapse. -/
theorem endomorphismComparison_positiveCollapse :
    endomorphismComparison f ≫ segalPositiveCollapse (𝟙 B) f =
      StableAdams.FreeSequentialSpectra.collapse (𝟙 B.nabla) (GammaSpace.nablaMap f) := by
  apply pushout.hom_ext
  · exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ segalPositiveCollapse (𝟙 B) f) (endomorphismComparison_base f))).trans
      ((segalPositiveCollapse_base (𝟙 B) f).trans (base_collapse _ _).symm)
  · exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ segalPositiveCollapse (𝟙 B) f) (endomorphismComparison_interval f))).trans
      ((segalPositiveCollapse_interval (𝟙 B) f).trans (homotopy_collapse _ _).symm)

/-- Positive boundary on the actual ordinary spectrified Γ cylinder. -/
def segalPositiveBoundary :
    (gammaCylinder (𝟙 B) f).nabla.stableHomotopyGroup 1 ⟶ B.nabla.stableHomotopyGroup 0 :=
  stableHomotopyGroupMap (segalPositiveCollapse (𝟙 B) f) 1 ≫ (Positive.sIso B.nabla 1).inv

/-- The bound comparison intertwines the original boundary and the actual Γ boundary. -/
theorem endomorphismComparison_positiveBoundary :
    stableHomotopyGroupMap (endomorphismComparison f) 1 ≫ segalPositiveBoundary f =
      positiveBoundary B.nabla (GammaSpace.nablaMap f) := by
  unfold segalPositiveBoundary positiveBoundary
  rw [← Category.assoc, ← stableHomotopyGroupMap_comp, endomorphismComparison_positiveCollapse]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
