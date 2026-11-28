module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.CoconeHomotopy
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.HomotopyExtension
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Nonconstant closed-loop images through the actual Segal comparison

Both endpoint equations construct the spectral extension from the original Γ homotopy.
The realized closed loop retains its full homotopy track and its original closing path.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory Topology StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open scoped unitInterval Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open ClosedMappingTorus

variable {B C : GammaSpace.{u}} (f : B ⟶ B) (j : B ⟶ C)
  (H : tensObj B interval ⟶ C)
  (h₀ : gammaEndpoint B 0 ≫ H = j)
  (h₁ : gammaEndpoint B 1 ≫ H = f ≫ j)

/-- The actual spectral extension of the supplied Γ homotopy and both ordered endpoints. -/
def segalHomotopyExtension : parallelCylinder (𝟙 B.nabla) (GammaSpace.nablaMap f) ⟶ C.nabla :=
  comparison (𝟙 B) f ≫ GammaSpace.nablaMap
    (gammaHomotopyExtension (𝟙 B) f j H (h₀.trans (Category.id_comp j).symm) h₁)

/-- The constructed nonconstant extension retains the original spectral base. -/
theorem segalHomotopyExtension_base :
    base (𝟙 B.nabla) (GammaSpace.nablaMap f) ≫ segalHomotopyExtension f j H h₀ h₁ =
      GammaSpace.nablaMap j :=
  comparison_homotopyExtension_base (𝟙 B) f j H _ _

/-- The whole original Γ homotopy, not only its endpoints, is the spectral interval image. -/
theorem segalHomotopyExtension_interval :
    homotopy (𝟙 B.nabla) (GammaSpace.nablaMap f) ≫ segalHomotopyExtension f j H h₀ h₁ =
      nablaTensInv B interval ≫ GammaSpace.nablaMap H :=
  comparison_homotopyExtension_interval (𝟙 B) f j H _ _

/-- The realized homotopy is constructed from the actual Segal extension. -/
def segalRealizedHomotopy :
    (realizedSpectrumMap (GammaSpace.nablaMap j)).Homotopy
      ((realizedSpectrumMap (GammaSpace.nablaMap j)).comp
        (realizedEnd (toSSet.map ((GammaSpace.nablaMap f).f 0)))) :=
  spectrumCoconeHomotopy (GammaSpace.nablaMap f) (GammaSpace.nablaMap j)
    (segalHomotopyExtension f j H h₀ h₁) (segalHomotopyExtension_base f j H h₀ h₁)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
