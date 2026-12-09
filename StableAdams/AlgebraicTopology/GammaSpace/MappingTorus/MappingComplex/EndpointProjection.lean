module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.TwoPointTensor
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Tensor.Diagonal
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Forward naturality of nonconstant Γ homotopy extensions

The two endpoint equations construct the retained spectral pushout descent.
Forward maps preserve both the base and the entire supplied homotopy.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

variable {B C D : GammaSpace.{u}} (a b : B ⟶ C) (j : C ⟶ D)
  (H : tensObj B interval ⟶ D)
  (h₀ : gammaEndpoint B 0 ≫ H = a ≫ j)
  (h₁ : gammaEndpoint B 1 ≫ H = b ≫ j)

include h₀ h₁

omit h₀ h₁

/-- Either actual endpoint is a section of the Γ interval projection. -/
theorem gammaEndpoint_projection (B : GammaSpace.{u}) (e : Fin 2) :
    gammaEndpoint B e ≫ tensEps B interval = 𝟙 B :=
  gamma_hom_ext fun _ => NatTrans.ext <| funext fun _ =>
    Pointed.Hom.ext (funext fun _ => rfl)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
