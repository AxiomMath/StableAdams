module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.LevelZeroFamilyEquiv
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.PointedMappingIso
import all StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
import all StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.LevelZeroFamilyEquiv
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.FamilyEquiv

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SmashingLocalization
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private suspendedTensorFamily_parameter braid_parameter from StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
open private suspended_chart parameterChart read_mate native_post from StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.LevelZeroFamilyEquiv
attribute [local instance] symSimplicial
private abbrev L := Lfree 0
private abbrev P := PtSSet.plus
private abbrev M (A B : PtSSet.{0}) := PtSSet.toSSet.obj (PtSSet.mapObj A B)

private theorem chart_parameter {K K' : SSet.{0}} (j : K ⟶ K') (A : PtSSet.{0}) :
    (parameterChart K A).inv ≫ (tensU.obj (L.obj A)).map j =
      L.map (PtSSet.smashMap (P.map j) (𝟙 A)) ≫ (parameterChart K' A).inv := by
  have h := suspendedTensorFamily_parameter j (𝟙 (PtSSet.smash (P.obj K') A))
  rw [suspended_chart, suspended_chart, CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at h
  apply (cancel_epi (parameterChart K A).hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

theorem nativeMixedLevelZeroFamily_parameter {K K' : SSet.{0}} {A : PtSSet.{0}} {Z : SymmetricSpectrum}
    (j : K ⟶ K') (h : K' ⟶ sHom (L.obj A) Z) :
    nativeMixedLevelZeroFamilyEquiv K A Z (j ≫ h) =
      PtSSet.smashMap (P.map j) (𝟙 A) ≫ nativeMixedLevelZeroFamilyEquiv K' A Z h := by
  obtain ⟨a,rfl⟩ := (adjS.homEquiv (X₁ := L.obj A) (X₂ := K') (X₃ := Z)).surjective h
  rw [← adjS.homEquiv_naturality_two, read_mate, read_mate, ← Category.assoc, chart_parameter,
    Category.assoc, Adjunction.homEquiv_naturality_left]

private def chart (K : SSet.{0}) (A : PtSSet.{0}) (Z : SymmetricSpectrum) :
    (K ⟶ sHom (L.obj A) Z) ≃ (K ⟶ M A ((Rlev 0).obj Z)) :=
  (nativeMixedLevelZeroFamilyEquiv K A Z).trans (PtSSet.curryEquivLeft.trans PtSSet.plusEquiv)

private theorem chart_nat {K K' : SSet.{0}} {A : PtSSet.{0}} {Z : SymmetricSpectrum}
    (j : K ⟶ K') (h : K' ⟶ sHom (L.obj A) Z) :
    chart K A Z (j ≫ h) = j ≫ chart K' A Z h := by
  change PtSSet.plusEquiv (PtSSet.curryEquiv (PtSSet.braidHom _ _ ≫
    nativeMixedLevelZeroFamilyEquiv K A Z (j ≫ h))) = _
  rw [nativeMixedLevelZeroFamily_parameter, ← Category.assoc, ← braid_parameter j A, Category.assoc,
    SeqFreeEnr.curryEquiv_naturality_left, SeqFreeEnr.plusEquiv_naturality_left]
  rfl

def nativeMixedLevelZeroMappingIso (A : PtSSet.{0}) (Z : SymmetricSpectrum) :
    sHom (L.obj A) Z ≅ M A ((Rlev 0).obj Z) :=
  Yoneda.ext _ _ (fun f => chart _ A Z f) (fun g => (chart _ A Z).symm g)
    (fun f => (chart _ A Z).symm_apply_apply f) (fun g => (chart _ A Z).apply_symm_apply g)
    (fun j f => chart_nat j f)

set_option maxHeartbeats 1500000 in
theorem nativeMixedLevelZeroMappingIso_family {K : SSet.{0}} {A : PtSSet.{0}} {Z : SymmetricSpectrum}
    (h : K ⟶ sHom (L.obj A) Z) :
    h ≫ (nativeMixedLevelZeroMappingIso A Z).hom =
      PtSSet.plusEquiv (PtSSet.curryEquivLeft (nativeMixedLevelZeroFamilyEquiv K A Z h)) := by
  have e := chart_nat (K := K) (K' := sHom (L.obj A) Z) (A := A) (Z := Z) h (𝟙 _)
  rw [Category.comp_id] at e
  exact e.symm

private theorem curry_post {K : SSet.{0}} {A B C : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) (u : B ⟶ C) :
    PtSSet.plusEquiv (PtSSet.curryEquivLeft (f ≫ u)) = PtSSet.plusEquiv (PtSSet.curryEquivLeft f) ≫
      PtSSet.toSSet.map (PtSSet.mapObjMap (A := A) u) := by
  change PtSSet.plusEquiv (PtSSet.curryEquiv (PtSSet.braidHom _ _ ≫ f ≫ u)) = _
  rw [← Category.assoc, SeqFreeEnr.curryEquiv_naturality_right, SeqFreeEnr.plusEquiv_naturality_right]
  rfl

theorem nativeMixedLevelZeroMappingIso_postFree {A B : PtSSet.{0}} {Z : SymmetricSpectrum} (u : L.obj B ⟶ Z) :
    ((sHomFunctor SymmetricSpectrum).obj (op (L.obj A))).map u ≫ (nativeMixedLevelZeroMappingIso A Z).hom =
      (nativeFreeZeroMappingIso A B).hom ≫ PtSSet.toSSet.map (PtSSet.mapObjMap (A := A)
        ((adjN 0).unit.app B ≫ (Rlev 0).map u)) := by
  obtain ⟨f,hf⟩ := (nativeSpectrumFamilyEquiv _ A B).surjective (𝟙 _)
  change nativeSpectrumFamily f = 𝟙 _ at hf
  have h₁ := nativeMixedLevelZeroMappingIso_family (nativeSpectrumFamily f ≫
    ((sHomFunctor SymmetricSpectrum).obj (op (L.obj A))).map u)
  rw [native_post, curry_post] at h₁
  have h₂ := nativeFreeZeroMappingIso_family f
  rw [hf, Category.id_comp] at h₁ h₂
  exact h₁.trans (congrArg (· ≫ _) h₂.symm)

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem nativePositiveCentralLevelZero_whole (p m : ℕ) :
    let A := PtTop.sing (commonRealPointed X m)
    let u := centralUnit p (L.obj A)
    nativePositiveEnrichedSingMap_toCentral X p m ≫ SSet.uliftFunctor.{1,0}.map
      (nativeMixedLevelZeroMappingIso A (Lc p (L.obj A))).hom =
    (nativePositiveEnrichedSingMap X m ≫ SSet.uliftFunctor.{1,0}.map (nativeFreeZeroMappingIso A A).hom) ≫
      SSet.uliftFunctor.{1,0}.map (PtSSet.toSSet.map (PtSSet.mapObjMap (A := A)
        ((adjN 0).unit.app A ≫ (Rlev 0).map u))) := by
  dsimp only
  unfold nativePositiveEnrichedSingMap_toCentral
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, nativeMixedLevelZeroMappingIso_postFree,
    CategoryTheory.Functor.map_comp, Category.assoc]

end StableAdams.EvenPicardSpectrum.MayRectification
