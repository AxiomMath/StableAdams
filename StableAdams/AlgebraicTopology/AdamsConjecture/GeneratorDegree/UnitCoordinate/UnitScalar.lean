module

public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.UnitEndomorphism
import StableAdams.AlgebraicTopology.Spectra.Symmetric.HomotopyCategory.PLocalizationMonoidal
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.ConnectiveComplexKTheory.CWTransport.SphereUnit
open StableAdams.LocalSphereUnitEndomorphism StableAdams.SectionedFibrationClassification.SymSp StableAdams.PLocalizationMonoidal
open StableAdams.MonoidalStableHomotopyCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] localToPMonoidal

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

/-- The ordinary stable unit endomorphism represented by a natural multiple of the unit class. -/
def unitScalar (s : ℕ) : End (𝟙_ H) := .of ((repM 0 _).symm (s • oneH))

theorem unitScalar_rep (s : ℕ) : repM 0 _ (unitScalar s).asHom = s • oneH :=
  (repM 0 _).apply_symm_apply _

theorem unitScalar_pmap (s : ℕ) {X : H} (f : 𝟙_ H ⟶ X) :
    repM 0 _ ((unitScalar s).asHom ≫ f) = s • repM 0 _ f := by
  rw [repM_comp', unitScalar_rep, map_nsmul]
  have h := repM_comp' 0 hoD.one f
  change repM 0 X (𝟙 (𝟙_ H) ≫ f) = pmap 0 f oneH at h
  exact congrArg (fun a ↦ s • a) (h.symm.trans (congrArg (repM 0 X) (Category.id_comp f)))

private abbrev coordinateUnit (p : ℕ) := Functor.Monoidal.εIso (toP p)

/-- The ordinary stable unit scalar carried by the actual monoidal localization. -/
def localizedUnitScalar (p s : ℕ) : End (𝟙_ (HP p)) :=
  .of ((coordinateUnit p).hom ≫ (toP p).map (unitScalar s).asHom ≫ (coordinateUnit p).inv)

theorem toPU_eq_monoidal (p : ℕ) {A : CofSp} (f : 𝟙_ H ⟶ ob A) :
    toPU p f = (coordinateUnit p).hom ≫ (toP p).map f ≫ (facP p).hom.app A := by
  have h : (coordinateUnit p).hom =
      (εP p).hom ≫ (facP p).inv.app (𝟙_ CofSp) ≫ (toP p).map (εH).inv := rfl
  rw [h]
  simp only [toPU, toPHom, Functor.map_comp, Category.assoc]

theorem localizedUnitScalar_toPU (p s : ℕ) {A : CofSp} (f : 𝟙_ H ⟶ ob A) :
    (localizedUnitScalar p s).asHom ≫ toPU p f = toPU p ((unitScalar s).asHom ≫ f) := by
  rw [toPU_eq_monoidal, toPU_eq_monoidal, localizedUnitScalar, Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem localizedUnitScalar_coordinate (p : ℕ) [Fact p.Prime] (s : ℕ) :
    unitEndEquiv p (localizedUnitScalar p s) = (s : StableAdams.ArithmeticFractureSquare.PLocal.R p) := by
  let Z := 𝟙_ SymmetricSpectrum
  let f := psiQ ≫ cofibrantToMonoidalHo.map (etaQ p Z)
  have h (u : 𝟙_ H ⟶ ob (KL p Z)) :
      unitEquivP p Z ((toPU p u) ≫ inv ((obPF p).map (etaQ p Z))) =
      (tauIso (Lc_J p Z)).hom (hUnitEquiv (KL p Z) u) := by
    rw [unitEquivP_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    change (tauIso (Lc_J p Z)).hom (hUnitEquiv (KL p Z)
      ((toPUEquiv p (KL_local p Z)).symm ((toPUEquiv p (KL_local p Z)) u))) = _
    rw [Equiv.symm_apply_apply]
  have eq : (eQ p).hom = toPU p f ≫ inv ((obPF p).map (etaQ p Z)) := by
    rw [show toPU p f = (eQ p).hom ≫ (obPF p).map (etaQ p Z) from toPU_psiQ p,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hu : hUnitEquiv (KL p Z) ((unitScalar s).asHom ≫ f) = s • hUnitEquiv (KL p Z) f := by
    change Φ0 0 (KL p Z) (repM 0 _ ((unitScalar s).asHom ≫ f)) =
      s • Φ0 0 (KL p Z) (repM 0 _ f)
    rw [unitScalar_pmap, map_nsmul]
  have hm : unitEquivP p Z ((localizedUnitScalar p s).asHom ≫ (eQ p).hom) =
      s • unitEquivP p Z (eQ p).hom := by
    rw [eq, ← Category.assoc, localizedUnitScalar_toPU, h, h, hu, map_nsmul]
  rw [unitEndEquiv_apply, hm, map_nsmul, localSpherePiZeroEquiv_eQ, nsmul_eq_mul, mul_one]

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
