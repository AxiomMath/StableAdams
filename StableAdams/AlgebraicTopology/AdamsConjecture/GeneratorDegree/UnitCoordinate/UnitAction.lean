module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.DegreeMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.UnitScalar
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Localization.Sphere.DegreeMap.Additivity
import StableAdams.AlgebraicTopology.Spectra.Symmetric.HomotopyCategory.PLocalizationMonoidal
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.LocalizedTwoSphere.LocalizationDegree
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.PLocalizationMonoidal
open StableAdams.LocalSphereUnitEndomorphism
open StableAdams.MonoidalStableHomotopyCategory StableAdams.ConnectiveComplexKTheory.SingularSmash StableAdams.ConnectiveComplexKTheory.CWTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] localToPMonoidal

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

universe u v

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The action of a unit endomorphism on an object using the left unitor. -/
def unitAction (a : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X :=
  (λ_ X).inv ≫ a ▷ X ≫ (λ_ X).hom

theorem unitAction_natural (a : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    unitAction a X ≫ f = f ≫ unitAction a Y := by
  simp only [unitAction, Category.assoc, ← leftUnitor_naturality, leftUnitor_inv_naturality_assoc]
  rw [← whisker_exchange_assoc]

theorem unitAction_tensor (a : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    unitAction a X ▷ Y = unitAction a (X ⊗ Y) := by
  rw [unitAction, unitAction, leftUnitor_tensor_hom, leftUnitor_tensor_inv, whiskerRight_tensor a X Y]
  simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

theorem unitAction_eval (a : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (evaluation : X ⊗ Y ≅ 𝟙_ C) :
    evaluation.inv ≫ unitAction a X ▷ Y ≫ evaluation.hom = a := by
  rw [unitAction_tensor, unitAction_natural, Iso.inv_hom_id_assoc]
  unfold unitAction
  rw [unitors_equal, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

variable {D : Type*} [Category D] [MonoidalCategory D]

theorem map_unitAction (F : C ⥤ D) [F.Monoidal] (a : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    F.map (unitAction a X) =
      unitAction ((Functor.Monoidal.εIso F).hom ≫ F.map a ≫
        (Functor.Monoidal.εIso F).inv) (F.obj X) := by
  simp only [unitAction, Functor.map_comp, Functor.Monoidal.map_leftUnitor_inv,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_whiskerRight,
    Category.assoc, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight]
  rfl

end Monoidal

private abbrev stableSphereCof : CofSp := fzC.obj (singFunctor.obj originalSphere)

private abbrev nativeStableMap (s : ℕ) : ob stableSphereCof ⟶ ob stableSphereCof :=
  (singFunctor ⋙ freeH).map (nativeDegreeMap (s : ℤ))

theorem nativeStableMap_pmap (s : ℕ) (i : ℤ) (x : piH i (ob stableSphereCof)) :
    pmap i (nativeStableMap s) x = s • x := by
  let e := cofibrantToMonoidalHo.mapIso (λ_ stableSphereCof)
  let f := singFunctor.map (nativeDegreeMap (s : ℤ))
  have he : e.hom ≫ nativeStableMap s = (smashH (𝟙_ CofSp)).map f ≫ e.hom := by
    change cofibrantToMonoidalHo.map (λ_ stableSphereCof).hom ≫
      cofibrantToMonoidalHo.map (fzC.map f) =
        cofibrantToMonoidalHo.map ((𝟙_ CofSp) ◁ fzC.map f) ≫
          cofibrantToMonoidalHo.map (λ_ stableSphereCof).hom
    rw [← Functor.map_comp, ← Functor.map_comp, leftUnitor_naturality]
  let z := pmap i e.inv x
  have hz : pmap i e.hom z = x := by rw [show z = pmap i e.inv x from rfl,
    ← pmap_comp, e.inv_hom_id, pmap_id]
  have h : pmap i ((smashH (𝟙_ CofSp)).map f) z = s • z :=
    pinch_nat_smul 2 (𝟙_ CofSp) i s z
  calc
    pmap i (nativeStableMap s) x =
        pmap i (e.hom ≫ nativeStableMap s) z := by rw [pmap_comp, hz]
    _ = pmap i e.hom (s • z) := by
      rw [he, pmap_comp]
      exact congrArg (pmap i e.hom) h
    _ = s • x := (map_nsmul (pmap i e.hom) s z).trans (congrArg (s • ·) hz)

private def extLeftAdd (A B : CofSp) (i : ℤ) (y : piH i (ob B)) :
    piH 0 (ob A) →+ piH i (ob A ⊗ ob B) where
  toFun x := ext 0 i i (zero_add i) x y
  map_zero' := by
    apply add_left_cancel (a := ext 0 i i (zero_add i) (0 : piH 0 (ob A)) y)
    simpa only [zero_add, add_zero] using
      (ext_add_left 0 i i (zero_add i) A B 0 0 y).symm
  map_add' x x' := ext_add_left 0 i i (zero_add i) A B x x' y

theorem unitAction_pmap (A : CofSp) (s : ℕ) (i : ℤ) (y : piH i (ob A)) :
    pmap i (unitAction (unitScalar s).asHom (ob A)) y = s • y := by
  let a := (unitScalar s).asHom
  let a' := (εH).inv ≫ a ≫ (εH).hom
  let e := whiskerRightIso (εH).symm (ob A) ≪≫ λ_ (ob A)
  let x := pmap 0 (εH).hom oneH
  have ha : pmap 0 a oneH = s • oneH := by
    have h := repM_comp' 0 hoD.one a
    change repM 0 _ (𝟙 _ ≫ a) = _ at h
    exact h.symm.trans ((congrArg (repM 0 _) (Category.id_comp a)).trans (unitScalar_rep s))
  have ha' : pmap 0 a' x = s • x := by
    dsimp only [a', x]
    rw [← pmap_comp, Iso.hom_inv_id_assoc, pmap_comp, ha, map_nsmul]
  have hx : ext 0 i i (zero_add i) x y = pmap i e.inv y := by
    have h := ext_natural 0 i i (zero_add i) (εH).hom (𝟙 (ob A)) oneH y
    rw [pmap_id, tensorHom_id, ext_unit_left, ← pmap_comp] at h
    exact h
  have hm := ext_natural 0 i i (zero_add i) a' (𝟙 (ob A)) x y
  rw [pmap_id, tensorHom_id, ha'] at hm
  have hmul : ext 0 i i (zero_add i) (s • x) y = s • ext 0 i i (zero_add i) x y :=
    map_nsmul (extLeftAdd (𝟙_ CofSp) A i y) s x
  rw [hmul, hx] at hm
  have he : unitAction a (ob A) = e.inv ≫ a' ▷ ob A ≫ e.hom := by
    simp only [unitAction, e, a', Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, ← comp_whiskerRight_assoc,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  calc
    _ = pmap i e.hom (pmap i (a' ▷ ob A) (pmap i e.inv y)) := by
      rw [he, pmap_comp, pmap_comp]
    _ = pmap i e.hom (s • pmap i e.inv y) := congrArg (pmap i e.hom) hm.symm
    _ = s • y := by rw [map_nsmul, ← pmap_comp, e.inv_hom_id, pmap_id]

theorem nativeStableMap_eq_unitAction (s : ℕ) :
    nativeStableMap s = unitAction (unitScalar s).asHom (ob stableSphereCof) := by
  let e : ob stableSphereCof ≅ hoD.S 2 :=
    cofibrantToMonoidalHo.mapIso (fzC.mapIso singSphereDisk) ≪≫ (cellDegreeIso 1).symm
  apply (cancel_epi e.inv).mp
  apply (repM 2 _).injective
  rw [repM_comp', repM_comp', nativeStableMap_pmap, unitAction_pmap]

theorem nativeDegreeMap_eq_unitAction (p s : ℕ) :
    (sigmaP p).map (nativeDegreeMap (s : ℤ)) =
      unitAction (localizedUnitScalar p s).asHom ((sigmaP p).obj originalSphere) := by
  change (obPF p).map (fzC.map (singFunctor.map (nativeDegreeMap (s : ℤ)))) = _
  rw [← toPHom_map]
  change toPHom p (nativeStableMap s) = _
  rw [nativeStableMap_eq_unitAction, toPHom, map_unitAction]
  let a := (localizedUnitScalar p s).asHom
  let e := (facP p).app stableSphereCof
  change e.inv ≫ unitAction a _ ≫ e.hom = unitAction a _
  exact (congrArg (e.inv ≫ ·) (unitAction_natural a e.hom)).trans (e.inv_hom_id_assoc _)

theorem shiftedDegreeMap_eq_unitAction (p s : ℕ) :
    (theta2 p).inv ≫ (sigmaP p).map (nativeDegreeMap (s : ℤ)) ≫ (theta2 p).hom =
      unitAction (localizedUnitScalar p s).asHom _ := by
  rw [nativeDegreeMap_eq_unitAction, unitAction_natural, Iso.inv_hom_id_assoc]

theorem shiftedDegreeMap_coordinate (p s : ℕ) [Fact p.Prime]
    {Y : HP p} (evaluation : obP p (SA (SA (𝟙_ CofSp))) ⊗ Y ≅ 𝟙_ (HP p)) :
    unitEndEquiv p (.of (evaluation.inv ≫
      ((theta2 p).inv ≫ (sigmaP p).map (nativeDegreeMap (s : ℤ)) ≫ (theta2 p).hom) ▷ Y ≫
      evaluation.hom)) = (s : StableAdams.ArithmeticFractureSquare.PLocal.R p) := by
  have h : evaluation.inv ≫
      ((theta2 p).inv ≫ (sigmaP p).map (nativeDegreeMap (s : ℤ)) ≫ (theta2 p).hom) ▷ Y ≫
      evaluation.hom = (localizedUnitScalar p s).asHom := by
    rw [shiftedDegreeMap_eq_unitAction, unitAction_eval]
  rw [h]
  exact localizedUnitScalar_coordinate p s

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
