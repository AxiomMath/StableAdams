module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.InvariantExtension
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.InvariantExtensionLoopClass
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Closing-path evaluation through the forward Segal comparison

The actual Γ invariant extension is evaluated on the retained spectral cylinder
and its ordered closed trace. The full constant interval and original closing
path remain the ones used by the retained mapping-torus model.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory Topology StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass StableAdams.SuspensionSpectrumHomEquiv
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerCylinder
open scoped unitInterval Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

open ClosedMappingTorus
variable {B C : GammaSpace.{u}} (f : B ⟶ B) (j : B ⟶ C) (hj : f ≫ j = j)

/-- The spectrified Γ extension sends the actual positive torus trace to its closing-path image. -/
theorem gammaInvariantExtension_stableTrace
    (x : SSet.toTop.obj (toSSet.obj (B.nabla.E 0)))
    (c : Path (realizedEnd (toSSet.map ((GammaSpace.nablaMap f).f 0)) x) x) :
    stableHomotopyGroupMap (GammaSpace.nablaMap (gammaInvariantExtension f j hj)) 1
      (stableHomotopyGroupMap (endomorphismComparison f) 1
        (stableTrace (parallelCylinder (𝟙 B.nabla) (GammaSpace.nablaMap f))
          ((loop (realizedEnd (toSSet.map ((GammaSpace.nablaMap f).f 0))) x c).map
            (spectrumCompare (GammaSpace.nablaMap f)).continuous))) =
      stableTrace C.nabla (invariantClosingLoop (GammaSpace.nablaMap f)
        (GammaSpace.nablaMap j) (nabla_invariant f j hj) x c) := by
  rw [← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp, comparison_invariantExtension]
  exact spectrumInvariantExtension_stableTrace (GammaSpace.nablaMap f)
    (GammaSpace.nablaMap j) (nabla_invariant f j hj) x c

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
