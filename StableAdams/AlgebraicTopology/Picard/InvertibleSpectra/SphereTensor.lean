module

public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.SphereCompact
public import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.SphereHomology
import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.SphereRecognition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Additive sphere shifts and uniqueness of the sphere degree

In the monoidal `p`-local homotopy category `HP p`, `[E] = cofReplP p E` (`R = ℤ_(p)`):

* `isoHP`: an isomorphism of the monoidal stable homotopy category `H` between cofibrant spectra gives one of
  `HP p` (actual comparison `toP`, `facP`);
* **`sphMulP`**: **the additive shift law** `[sph d] ⊗ [sph d'] ≅ [sph (d + d')]`, for all `d d' : ℤ`, from the
  monoidal structure of `obPF`, `μI`, the sphere identifications `sphIso`/`qsphIso` and the sphere
  family isomorphisms `hoD.εh`; **`unitHP`**: `𝟙 ≅ [sph 0]`;
* **`invertible_degree_unique`**: the sphere degree of an object of `HP p` is unique.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.MonoidalStableHomotopyCategory
open StableAdams.IntervalObjectMappingCone StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.CWedge StableAdams.ConnectiveComplexKTheory.ModStab

variable (p : ℕ)

/-- **An isomorphism of `H` between cofibrant spectra gives an isomorphism of `HP p`.** -/
def isoHP {A B : CofSp} (e : ob A ≅ ob B) : obP p A ≅ obP p B :=
  ((facP p).app A).symm ≪≫ (toP p).mapIso e ≪≫ (facP p).app B

/-- `[sph d] ⊗ [sph d'] ≅ [sph (d + d')]` in `H`. -/
def sphMulH (d d' : ℤ) : ob (Hom.Kq (sph d)) ⊗ ob (Hom.Kq (sph d')) ≅ ob (Hom.Kq (sph (d + d'))) :=
  tensorIso (qsphIso d) (qsphIso d') ≪≫ (hoD.εh d d' (d + d') rfl).symm ≪≫ (qsphIso (d + d')).symm

/-- **The additive shift law** `[sph d] ⊗ [sph d'] ≅ [sph (d + d')]` in `HP p`. -/
def sphMulP (d d' : ℤ) :
    (cofReplP p).obj (sph d) ⊗ (cofReplP p).obj (sph d') ≅ (cofReplP p).obj (sph (d + d')) :=
  Functor.Monoidal.μIso (obPF p) (QcF.obj (sph d)) (QcF.obj (sph d')) ≪≫
    isoHP p ((μI (QcF.obj (sph d)) (QcF.obj (sph d'))).symm ≪≫ sphMulH d d')

/-- **The unit is the zero sphere**: `𝟙 ≅ [sph 0]` in `HP p`. -/
def unitHP : 𝟙_ (HP p) ≅ (cofReplP p).obj (sph 0) :=
  εP p ≪≫ isoHP p ((εH).symm ≪≫ (qsphIso 0).symm)

variable [Fact p.Prime]

/-- **The sphere degree of an object of `HP p` is unique.** -/
theorem invertible_degree_unique (X : SymmetricSpectrum) {d d₁ : ℤ} (e : (cofReplP p).obj X ≅ (cofReplP p).obj (sph d))
    (e₁ : (cofReplP p).obj X ≅ (cofReplP p).obj (sph d₁)) : d = d₁ :=
  sphere_degree_unique_HP p (e.symm ≪≫ e₁)

end StableAdams.PLocalPicardGroup.InvertibleSpectra
