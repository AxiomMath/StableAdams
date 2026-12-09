module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
import all StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
public import Batteries.Tactic.OpenPrivate
public import Mathlib.Tactic.TypeStar

@[expose] public section

open CategoryTheory MonoidalCategory SimplicialCategory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SmashingLocalization

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private suspensionPlusIso suspendedTensorFamily from StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
attribute [local instance] symSimplicial
private abbrev L := Lfree 0
private abbrev P := PtSSet.plus

private def swap (A B : PtSSet.{0}) : PtSSet.smash A B ≅ PtSSet.smash B A where
  hom := PtSSet.braidHom A B
  inv := PtSSet.braidHom B A
  hom_inv_id := PtSSet.braidHom_braidHom _ _
  inv_hom_id := PtSSet.braidHom_braidHom _ _

private def parameterChart (K : SSet.{0}) (A : PtSSet.{0}) :
    (tensU.obj (L.obj A)).obj K ≅ L.obj (PtSSet.smash (P.obj K) A) :=
  whiskerLeftIso (L.obj A) (suspensionPlusIso.app K) ≪≫ VEnr.kap 0 A K ≪≫ L.mapIso (swap A (P.obj K))

def nativeMixedLevelZeroFamilyEquiv (K : SSet.{0}) (A : PtSSet.{0}) (Z : SymmetricSpectrum) :
    (K ⟶ sHom (L.obj A) Z) ≃ (PtSSet.smash (P.obj K) A ⟶ (Rlev 0).obj Z) :=
  (adjS.homEquiv (X₁ := L.obj A) (X₂ := K) (X₃ := Z)).symm.trans (((parameterChart K A).homCongr (Iso.refl Z)).trans
    ((adjN 0).homEquiv _ Z))

private theorem cancel_chart {C : Type*} [Category* C] {Y Y' Z : C} {H T : Type*}
    (e : (Y ⟶ Z) ≃ H) (c : Y ≅ Y') (t : (Y' ⟶ Z) ≃ T) (a : Y ⟶ Z) :
    (e.symm.trans ((c.homCongr (Iso.refl Z)).trans t)) (e a) = t (c.inv ≫ a) := by
  change t (c.inv ≫ e.symm (e a) ≫ 𝟙 _) = _
  rw [Equiv.symm_apply_apply, Category.comp_id]

private theorem read_mate {K : SSet.{0}} {A : PtSSet.{0}} {Z : SymmetricSpectrum}
    (a : (tensU.obj (L.obj A)).obj K ⟶ Z) :
    nativeMixedLevelZeroFamilyEquiv K A Z (adjS.homEquiv (X₁ := L.obj A) (X₂ := K) (X₃ := Z) a) =
      (adjN 0).homEquiv _ Z ((parameterChart K A).inv ≫ a) :=
  cancel_chart (adjS.homEquiv (X₁ := L.obj A) (X₂ := K) (X₃ := Z)) (parameterChart K A) ((adjN 0).homEquiv _ Z) a

theorem nativeMixedLevelZeroFamily_post {K : SSet.{0}} {A : PtSSet.{0}} {Z W : SymmetricSpectrum}
    (h : K ⟶ sHom (L.obj A) Z) (f : Z ⟶ W) :
    nativeMixedLevelZeroFamilyEquiv K A W (h ≫ ((sHomFunctor SymmetricSpectrum).obj (op (L.obj A))).map f) =
      nativeMixedLevelZeroFamilyEquiv K A Z h ≫ (Rlev 0).map f := by
  obtain ⟨a,rfl⟩ := (adjS.homEquiv (X₁ := L.obj A) (X₂ := K)).surjective h
  rw [← adjS.homEquiv_naturality_three, read_mate, read_mate, ← Category.assoc,
    Adjunction.homEquiv_naturality_right]

private theorem suspended_chart {K : SSet.{0}} {A B : PtSSet.{0}} (f : PtSSet.smash (P.obj K) A ⟶ B) :
    suspendedTensorFamily f = (parameterChart K A).hom ≫ L.map f := by
  simp only [suspendedTensorFamily, parameterChart, Iso.trans_hom, whiskerLeftIso_hom, Functor.mapIso_hom,
    swap, Category.assoc, CategoryTheory.Functor.map_comp]
  rfl

theorem nativeMixedLevelZeroFamily_native {K : SSet.{0}} {A B : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) :
    nativeMixedLevelZeroFamilyEquiv K A (L.obj B) (nativeSpectrumFamily f) =
      f ≫ (adjN 0).unit.app B := by
  change nativeMixedLevelZeroFamilyEquiv K A (L.obj B) (adjS.homEquiv (suspendedTensorFamily f)) = _
  rw [read_mate, suspended_chart, Iso.inv_hom_id_assoc, Adjunction.homEquiv_unit]
  exact ((adjN 0).unit.naturality f).symm

private theorem native_post {K : SSet.{0}} {A B : PtSSet.{0}} {Z : SymmetricSpectrum}
    (f : PtSSet.smash (P.obj K) A ⟶ B) (u : L.obj B ⟶ Z) :
    nativeMixedLevelZeroFamilyEquiv K A Z
      (nativeSpectrumFamily f ≫ ((sHomFunctor SymmetricSpectrum).obj (op (L.obj A))).map u) =
      f ≫ (adjN 0).unit.app B ≫ (Rlev 0).map u :=
  (nativeMixedLevelZeroFamily_post (K := K) (A := A) (Z := L.obj B) (W := Z) (nativeSpectrumFamily f) u).trans
    ((congrArg (· ≫ (Rlev 0).map u) (nativeMixedLevelZeroFamily_native f)).trans (Category.assoc _ _ _))

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

end StableAdams.EvenPicardSpectrum.MayRectification
