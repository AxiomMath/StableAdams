module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.SuspensionCollapse
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.CylinderNaturality
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Boundary.CollapseNaturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Forward naturality of the positive Γ boundary

The actual Γ pushout map preserves the positive collapse on its base and entire
interval. Simplicial restrictions retain the original ordered suspension quotient.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open StableAdams.HomotopyCoequalizerCylinder StableAdams.SequentialMappingCone.OrderedStableSuspension StableAdams.HomotopyCoequalizerBoundary
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

variable {B C B' C' : GammaSpace.{u}} {a b : B ⟶ C} {a' b' : B' ⟶ C'}
  (i : B ⟶ B') (j : C ⟶ C') (ha : a ≫ j = i ≫ a') (hb : b ≫ j = i ≫ b')

/-- The actual forward Γ pushout map preserves the positive collapse. -/
theorem segalPositiveCollapse_natural :
    GammaSpace.nablaMap (gammaCylinderMap i j ha hb) ≫ segalPositiveCollapse a' b' =
      segalPositiveCollapse a b ≫ suspensionFunctor.map (GammaSpace.nablaMap i) := by
  apply (cancel_epi (comparison a b)).mp
  rw [← Category.assoc, ← comparison_natural i j ha hb, Category.assoc,
    comparison_positiveCollapse, ← Category.assoc, comparison_positiveCollapse]
  exact StableAdams.SuspensionBoundaryPushout.collapse_natural (GammaSpace.nablaMap i)
    (GammaSpace.nablaMap j) (nabla_parallelMap i j ha) (nabla_parallelMap i j hb)

variable {D D' : GammaSpace.{u}} (f : D ⟶ D) (f' : D' ⟶ D')
  (h : D ⟶ D') (hh : f ≫ h = h ≫ f')

/-- Positive collapse is natural for the literal identity-endpoint Γ cylinders. -/
theorem segalEndomorphismPositiveCollapse_natural :
    GammaSpace.nablaMap (gammaCylinderMap h h (by simp) hh) ≫
      segalPositiveCollapse (𝟙 D') f' =
        segalPositiveCollapse (𝟙 D) f ≫ suspensionFunctor.map (GammaSpace.nablaMap h) :=
  segalPositiveCollapse_natural h h (by simp) hh

/-- The actual forward equivariant Γ map intertwines positive boundaries. -/
theorem segalPositiveBoundary_natural :
    stableHomotopyGroupMap (GammaSpace.nablaMap (gammaCylinderMap h h (by simp) hh)) 1 ≫
      segalPositiveBoundary f' = segalPositiveBoundary f ≫ stableHomotopyGroupMap (GammaSpace.nablaMap h) 0 := by
  have hc := congrArg (fun m => stableHomotopyGroupMap m 1)
    (segalEndomorphismPositiveCollapse_natural f f' h hh)
  rw [stableHomotopyGroupMap_comp, stableHomotopyGroupMap_comp] at hc
  unfold segalPositiveBoundary
  rw [← Category.assoc, hc, Category.assoc, Positive.sIso_inv_natural, ← Category.assoc]
  rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
