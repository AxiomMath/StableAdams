module

public import StableAdams.AlgebraicTopology.Spectra.Homology.EilenbergMacLane
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.CompositeZero
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.TensoredPuppeExactness
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual long exact sequence of `H_*(−; A)` for the native `HA`

For a commutative ring `A` (in particular `A = R_(p)` and `A = ZMod p`) and the native `HA`, the
unconditional exactness of the actual homology long exact sequence, with the `A`-linear induced maps `hmapA` and the actual boundary `hcofBdry`.
-/

open CategoryTheory MonoidalCategory MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.Spec

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry

variable (A : Type) [CommRing A]

theorem les_exact_target (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    Function.Exact (hmapA A i (cofRep.map f)) (hmapA A i (incl f)) :=
  les_exact_target' (HA A) i f

theorem les_exact_cone (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    Function.Exact (hmapA A (i + 1) (incl f)) (hcofBdry (HA A) i f) :=
  les_exact_cone' (HA A) i f

theorem les_exact_source (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    Function.Exact (hcofBdry (HA A) i f) (hmapA A i f) :=
  les_exact_source' (HA A) i f

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.Spec
