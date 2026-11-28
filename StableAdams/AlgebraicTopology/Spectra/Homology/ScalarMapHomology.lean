module

public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.BoundaryLinear
public import StableAdams.AlgebraicTopology.Spectra.Homology.EilenbergMacLane
public import StableAdams.AlgebraicTopology.Spectra.Homology.ScalarMap
import StableAdams.AlgebraicTopology.Spectra.Homology.ScalarMapPiZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# On homology, the actual multiplication by `r` is the scalar `r`
-/

open CategoryTheory Limits MonoidalCategory MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefBockstein

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.EilenbergMacLaneRingSpectrum
  StableAdams.EilenbergMacLanePiZero StableAdams.AlgebraicPermutativeCategories.CoefProduct

variable {R : Type} [CommRing R] (r : R)

/-- `multSp r` is also linear in the left factor (commutativity of `HA`). -/
theorem multSp_left :
    (multSp r ▷ coefficientSpectrum R) ≫ (μ : coefficientSpectrum R ⊗ coefficientSpectrum R ⟶ _) = μ ≫ multSp r := by
  rw [← IsCommMonObj.mul_comm (coefficientSpectrum R), ← Category.assoc, BraidedCategory.braiding_naturality_left,
    Category.assoc, ← multSp_linear, Category.assoc]

/-- **`multSp r` is left multiplication by its strict class** `η ≫ multSp r`. -/
theorem multSp_lself : multSp r = Hom.lself (coefficientSpectrum R) (η ≫ multSp r) := by
  rw [Hom.lself, comp_whiskerRight, Category.assoc, multSp_left, ← Category.assoc (η ▷ _),
    MonObj.one_mul, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- **The strict class of `multSp r` is `r` under the actual chart.** -/
theorem cls_multSp : cls (η ≫ multSp r) = (coefficientRingEquiv R).symm r := by
  apply (coefficientRingEquiv R).injective
  rw [RingEquiv.apply_symm_apply, coefficientRingEquiv_apply, normalized_post]
  have h1 : normalized R (cls (η : 𝟙_ SymmetricSpectrum ⟶ coefficientSpectrum R)) = 1 := coefficientRingEquiv_unit R
  rw [h1, _root_.mul_one]

/-- **On `H_*(E; A)`, the actual multiplication-by-`r` map induces the scalar action of `r`.** -/
theorem cmap_multSp (i : ℤ) (E : StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.SymmetricSpectrum) (x : Spec.H R i E) :
    Hom.cmap (multSp r) i E x = r • x := by
  rw [Spec.smul_def, ← cls_multSp, Hom.smul_cls_cmap, ← multSp_lself]

end StableAdams.AlgebraicPermutativeCategories.CoefBockstein
