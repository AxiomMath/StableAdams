module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.IntegerPinch
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.Degree.UnitDegree
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.SubdivisionLoop
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.UnitAction
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.Spectra.Symmetric.HomotopyCategory.PLocalizationMonoidal
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.RankOneDegreeMap
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.LocalizedTwoSphere.LocalizationDegree
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.PLocalizationMonoidal
open StableAdams.LocalSphereUnitEndomorphism StableAdams.ConnectiveComplexKTheory.CWTransport.SphereUnit StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.MonoidalStableHomotopyCategory StableAdams.ConnectiveComplexKTheory.SingularSmash StableAdams.ConnectiveComplexKTheory.CWTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] localToPMonoidal

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

/-- The ordinary stable unit endomorphism represented by a signed multiple of the unit class. -/
def unitIntScalar (s : ℤ) : End (𝟙_ H) := .of ((repM 0 _).symm (s • oneH))

theorem unitIntScalar_rep (s : ℤ) : repM 0 _ (unitIntScalar s).asHom = s • oneH :=
  (repM 0 _).apply_symm_apply _

theorem unitIntScalar_pmap (s : ℤ) {X : H} (f : 𝟙_ H ⟶ X) :
    repM 0 _ ((unitIntScalar s).asHom ≫ f) = s • repM 0 _ f := by
  rw [repM_comp', unitIntScalar_rep, map_zsmul]
  have h := repM_comp' 0 hoD.one f
  change repM 0 X (𝟙 (𝟙_ H) ≫ f) = pmap 0 f oneH at h
  exact congrArg (fun a ↦ s • a) (h.symm.trans (congrArg (repM 0 X) (Category.id_comp f)))

private abbrev coordinateIntUnit (p : ℕ) := Functor.Monoidal.εIso (toP p)

/-- The ordinary stable unit scalar carried by the actual monoidal localization. -/
def localizedUnitIntScalar (p : ℕ) (s : ℤ) : End (𝟙_ (HP p)) :=
  .of ((coordinateIntUnit p).hom ≫ (toP p).map (unitIntScalar s).asHom ≫ (coordinateIntUnit p).inv)

theorem localizedUnitIntScalar_toPU (p : ℕ) (s : ℤ) {A : CofSp} (f : 𝟙_ H ⟶ ob A) :
    (localizedUnitIntScalar p s).asHom ≫ toPU p f = toPU p ((unitIntScalar s).asHom ≫ f) := by
  rw [toPU_eq_monoidal, toPU_eq_monoidal, localizedUnitIntScalar, Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem localizedUnitIntScalar_coordinate (p : ℕ) [Fact p.Prime] (s : ℤ) :
    unitEndEquiv p (localizedUnitIntScalar p s) = (s : StableAdams.ArithmeticFractureSquare.PLocal.R p) := by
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
  have hu : hUnitEquiv (KL p Z) ((unitIntScalar s).asHom ≫ f) = s • hUnitEquiv (KL p Z) f := by
    change Φ0 0 (KL p Z) (repM 0 _ ((unitIntScalar s).asHom ≫ f)) =
      s • Φ0 0 (KL p Z) (repM 0 _ f)
    rw [unitIntScalar_pmap, map_zsmul]
  have hm : unitEquivP p Z ((localizedUnitIntScalar p s).asHom ≫ (eQ p).hom) =
      s • unitEquivP p Z (eQ p).hom := by
    rw [eq, ← Category.assoc, localizedUnitIntScalar_toPU, h, h, hu, map_zsmul]
  rw [unitEndEquiv_apply, hm, map_zsmul, localSpherePiZeroEquiv_eQ, zsmul_eq_mul, mul_one]

private abbrev signedSphereCof : CofSp := fzC.obj (singFunctor.obj originalSphere)

private def signedExtLeftAdd (A B : CofSp) (i : ℤ) (y : piH i (ob B)) :
    piH 0 (ob A) →+ piH i (ob A ⊗ ob B) where
  toFun x := ext 0 i i (zero_add i) x y
  map_zero' := by
    apply add_left_cancel (a := ext 0 i i (zero_add i) (0 : piH 0 (ob A)) y)
    simpa only [zero_add, add_zero] using
      (ext_add_left 0 i i (zero_add i) A B 0 0 y).symm
  map_add' x x' := ext_add_left 0 i i (zero_add i) A B x x' y

theorem unitAction_int_pmap (A : CofSp) (s : ℤ) (i : ℤ) (y : piH i (ob A)) :
    pmap i (unitAction (unitIntScalar s).asHom (ob A)) y = s • y := by
  let a := (unitIntScalar s).asHom
  let a' := (εH).inv ≫ a ≫ (εH).hom
  let e := whiskerRightIso (εH).symm (ob A) ≪≫ λ_ (ob A)
  let x := pmap 0 (εH).hom oneH
  have ha : pmap 0 a oneH = s • oneH := by
    have h := repM_comp' 0 hoD.one a
    change repM 0 _ (𝟙 _ ≫ a) = _ at h
    exact h.symm.trans ((congrArg (repM 0 _) (Category.id_comp a)).trans (unitIntScalar_rep s))
  have ha' : pmap 0 a' x = s • x := by
    dsimp only [a', x]
    rw [← pmap_comp, Iso.hom_inv_id_assoc, pmap_comp, ha, map_zsmul]
  have hx : ext 0 i i (zero_add i) x y = pmap i e.inv y := by
    have h := ext_natural 0 i i (zero_add i) (εH).hom (𝟙 (ob A)) oneH y
    rw [pmap_id, tensorHom_id, ext_unit_left, ← pmap_comp] at h
    exact h
  have hm := ext_natural 0 i i (zero_add i) a' (𝟙 (ob A)) x y
  rw [pmap_id, tensorHom_id, ha'] at hm
  have hmul : ext 0 i i (zero_add i) (s • x) y = s • ext 0 i i (zero_add i) x y :=
    map_zsmul (signedExtLeftAdd (𝟙_ CofSp) A i y) s x
  rw [hmul, hx] at hm
  have he : unitAction a (ob A) = e.inv ≫ a' ▷ ob A ≫ e.hom := by
    simp only [unitAction, e, a', Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, ← comp_whiskerRight_assoc,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  calc
    _ = pmap i e.hom (pmap i (a' ▷ ob A) (pmap i e.inv y)) := by
      rw [he, pmap_comp, pmap_comp]
    _ = pmap i e.hom (s • pmap i e.inv y) := congrArg (pmap i e.hom) hm.symm
    _ = s • y := by rw [map_zsmul, ← pmap_comp, e.inv_hom_id, pmap_id]

theorem nativeStableIntMap_eq_unitAction (s : ℤ) :
    nativeStableIntMap s = unitAction (unitIntScalar s).asHom (ob signedSphereCof) := by
  let e : ob signedSphereCof ≅ hoD.S 2 :=
    cofibrantToMonoidalHo.mapIso (fzC.mapIso singSphereDisk) ≪≫ (cellDegreeIso 1).symm
  apply (cancel_epi e.inv).mp
  apply (repM 2 _).injective
  rw [repM_comp', repM_comp', nativeStableIntMap_pmap, unitAction_int_pmap]

theorem nativeIntDegreeMap_eq_unitAction (p : ℕ) (s : ℤ) :
    (sigmaP p).map (nativeDegreeMap (s : ℤ)) =
      unitAction (localizedUnitIntScalar p s).asHom ((sigmaP p).obj originalSphere) := by
  change (obPF p).map (fzC.map (singFunctor.map (nativeDegreeMap (s : ℤ)))) = _
  rw [← toPHom_map]
  change toPHom p (nativeStableIntMap s) = _
  rw [nativeStableIntMap_eq_unitAction, toPHom, map_unitAction]
  let a := (localizedUnitIntScalar p s).asHom
  let e := (facP p).app signedSphereCof
  change e.inv ≫ unitAction a _ ≫ e.hom = unitAction a _
  exact (congrArg (e.inv ≫ ·) (unitAction_natural a e.hom)).trans (e.inv_hom_id_assoc _)

theorem shiftedIntDegreeMap_eq_unitAction (p : ℕ) (s : ℤ) :
    (theta2 p).inv ≫ (sigmaP p).map (nativeDegreeMap (s : ℤ)) ≫ (theta2 p).hom =
      unitAction (localizedUnitIntScalar p s).asHom _ := by
  rw [nativeIntDegreeMap_eq_unitAction, unitAction_natural, Iso.inv_hom_id_assoc]

open StableAdams.EvenPicardSpectrum.MayRectification StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.ContData

variable (p : ℕ) [Fact p.Prime]
private abbrev J := singularLocalTwoSphere p
private abbrev V := asCofSpectrum (StableAdams.GammaSpaceHomotopyTheory.PtTop.sing (commonRealPointed (J p) 0))

theorem nativeRankOneLabel_intUnitAction (g : SM (J p) 1) (s : ℤ)
    (hs : (originalMayPositiveLabelDegree p 0 g : StableAdams.ArithmeticFractureSquare.PLocal.R p) = s) :
    (obPF p).map (nativePositiveSuspendedLabel (J p) g) =
      unitAction (localizedUnitIntScalar p s).asHom ((obPF p).obj (V p)) := by
  let e := specifiedComparison p (nativeUnarySpecifiedModel p 0)
  apply (cancel_mono e.hom).mp
  exact (nativeRankOneSuspendedLabel_degreeSquare p g s hs).trans
    ((congrArg (e.hom ≫ ·) (shiftedIntDegreeMap_eq_unitAction p s)).trans
      (unitAction_natural (localizedUnitIntScalar p s).asHom e.hom).symm)

theorem nativeRankOneLabel_intCoordinate (g : SM (J p) 1) (s : ℤ)
    (hs : (originalMayPositiveLabelDegree p 0 g : StableAdams.ArithmeticFractureSquare.PLocal.R p) = s)
    {Y : HP p} (evaluation : (obPF p).obj (V p) ⊗ Y ≅ 𝟙_ (HP p)) :
    unitEndEquiv p (.of (evaluation.inv ≫
      ((obPF p).map (nativePositiveSuspendedLabel (J p) g)) ▷ Y ≫ evaluation.hom)) =
        (s : StableAdams.ArithmeticFractureSquare.PLocal.R p) := by
  have h : evaluation.inv ≫
      ((obPF p).map (nativePositiveSuspendedLabel (J p) g)) ▷ Y ≫ evaluation.hom =
        (localizedUnitIntScalar p s).asHom := by
    rw [nativeRankOneLabel_intUnitAction p g s hs, unitAction_eval]
  rw [h]
  exact localizedUnitIntScalar_coordinate p s

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
