module

public import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.SphereHomology
public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.HomologyBoundary
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.CompositeZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homology along stable equivalences, and the additive homology boundary

For a monoid `K` of symmetric spectra:

* `hmapAdd_bijective_of_WOmega`: the homology `H_i(-; K)` of a stable equivalence is bijective;
* `σinv_eq`, `hatInv_eq`: `σinv` and `hatInv` are the inverses of the additive equivalences `σE`
  and `hatE`;
* `hbdryAdd`: the homology boundary `hbdry` along a map `δ` into `L ⊗ −`, as an additive map
  (`hbdryAdd_apply`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry

variable (K : SymmetricSpectrum) [MonObj K]

/-! ### Homology along stable equivalences and replacements -/

omit [MonObj K] in
/-- Homology of a stable equivalence is bijective. -/
theorem hmapAdd_bijective_of_WOmega (i : ℤ) {E E' : SymmetricSpectrum} (w : E ⟶ E') (hw : WOmega w) :
    Function.Bijective (Hom.hmapAdd K i w) :=
  Hom.trueGroups_bij _ (whiskerLeft_WOmega_of_cof_arbitrary K (cofRep_cofibrant _) (cofRep_cofibrant _) _
    (cofRep_map_WOmega w hw)) i

/-- `σinv` is the inverse of the additive suspension `σE`. -/
theorem σinv_eq (i : ℤ) (X : Ho.H) (z : piH (i + 1) (hoD.L ⊗ X)) : σinv i X z = (σE i X).symm z := by
  apply (σE i X).injective
  rw [AddEquiv.apply_symm_apply]
  exact σ_σinv i z

/-- `hatInv` is the inverse of the additive `hatE`. -/
theorem hatInv_eq (i : ℤ) (E : SymmetricSpectrum) (w : piH i (ob (Hom.Kq K) ⊗ ob (Hom.Kq E))) :
    Hom.hatInv K i E w = (hatE K i E).symm w := by
  apply (hatE K i E).injective
  rw [AddEquiv.apply_symm_apply]
  exact Hom.hat_hatInv K i w

/-- The homology boundary `hbdry` along `δ`, as an additive map. -/
def hbdryAdd (i : ℤ) {E' E : SymmetricSpectrum} (δ : ob (Hom.Kq E') ⟶ hoD.L ⊗ ob (Hom.Kq E)) :
    Hom.hom K (i + 1) E' →+ Hom.hom K i E :=
  ((hatE K i E).symm.toAddMonoidHom.comp ((σE i _).symm.toAddMonoidHom.comp
    (pmap (i + 1) (ob (Hom.Kq K) ◁ δ ≫ eM (ob (Hom.Kq K)) hoD.L (ob (Hom.Kq E)))))).comp
    (hatE K (i + 1) E').toAddMonoidHom

theorem hbdryAdd_apply (i : ℤ) {E' E : SymmetricSpectrum} (δ : ob (Hom.Kq E') ⟶ hoD.L ⊗ ob (Hom.Kq E))
    (x : Hom.hom K (i + 1) E') : hbdryAdd K i δ x = Hom.hbdry K i δ x := by
  change (hatE K i E).symm ((σE i _).symm (pmap (i + 1) _ (hatE K (i + 1) E' x))) = _
  rw [← σinv_eq, ← hatInv_eq]
  rfl

variable (A : Type) [CommRing A]

end StableAdams.PLocalPicardGroup.InvertibleSpectra
