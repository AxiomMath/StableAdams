module

public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.SphereCompact
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CategoryTheory.catToReflQuiver
noncomputable section

namespace StableAdams.LocalSphereUnitEndomorphism
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.SectionedFibrationClassification.SymSp StableAdams.AlgebraicPermutativeCategories.CoefProduct
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.SmashingLocalization
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.MonoidalStableHomotopyCategory
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SectionedFibrationClassification.CWedge

theorem unitEquivP_post_additive (p : ℕ) {Z Z' : SymmetricSpectrum}
    (ψ : obP p (QcF.obj Z) ⟶ obP p (QcF.obj Z')) :
    ∃ a : (piSeq 0).obj (Lc p Z) →+ (piSeq 0).obj (Lc p Z'),
      ∀ u : 𝟙_ (HP p) ⟶ obP p (QcF.obj Z),
        unitEquivP p Z' (u ≫ ψ) = a (unitEquivP p Z u) := by
  let i := asIso ((obPF p).map (etaQ p Z))
  let i' := asIso ((obPF p).map (etaQ p Z'))
  obtain ⟨g, hg⟩ := HP_rep p (KL_local p Z') (i.inv ≫ ψ ≫ i'.hom)
  have hsq : ψ ≫ i'.hom = i.hom ≫ (obPF p).map (cofHom g) := by
    rw [← hg]
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  let a : (piSeq 0).obj (Lc p Z) →+ (piSeq 0).obj (Lc p Z') :=
    (tauIso (Lc_J p Z')).hom.hom.comp
      (((trueGroups 0).map g).hom.comp (tauIso (Lc_J p Z)).inv.hom)
  refine ⟨a, fun u => ?_⟩
  rw [unitEquivP_apply, unitEquivP_apply]
  change (tauIso (Lc_J p Z')).hom
    (hUnitEquiv (KL p Z') ((toPUEquiv p (KL_local p Z')).symm
      ((u ≫ ψ) ≫ i'.hom))) = _
  rw [Category.assoc, hsq, ← Category.assoc, toPUEquiv_symm_natural p (KL_local p Z)
    (KL_local p Z'), hUnitEquiv_natural]
  change (tauIso (Lc_J p Z')).hom ((trueGroups 0).map g _) = _
  let b := hUnitEquiv (KL p Z) ((toPUEquiv p (KL_local p Z)).symm (u ≫ i.hom))
  have hi : (tauIso (Lc_J p Z)).inv ((tauIso (Lc_J p Z)).hom b) = b := by
    exact ConcreteCategory.congr_hom (tauIso (Lc_J p Z)).hom_inv_id b
  change (tauIso (Lc_J p Z')).hom ((trueGroups 0).map g b) =
    (tauIso (Lc_J p Z')).hom ((trueGroups 0).map g
      ((tauIso (Lc_J p Z)).inv ((tauIso (Lc_J p Z)).hom b)))
  rw [hi]

end StableAdams.LocalSphereUnitEndomorphism
