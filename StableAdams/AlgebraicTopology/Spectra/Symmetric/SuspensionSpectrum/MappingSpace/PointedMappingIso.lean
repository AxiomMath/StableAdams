module

import all StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.MappingSimplex
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.FamilyEquiv

@[expose] public section

open CategoryTheory Simplicial SimplicialCategory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SmashingLocalization StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SectionedFibrationClassification.CBar

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private braid_parameter from StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
attribute [local instance] symSimplicial
private abbrev L := Lfree 0
private abbrev M (A B : PtSSet.{0}) := PtSSet.toSSet.obj (PtSSet.mapObj A B)

private def chart (K : SSet.{0}) (A B : PtSSet.{0}) :
    (K ⟶ sHom (L.obj A) (L.obj B)) ≃ (K ⟶ M A B) :=
  (nativeSpectrumFamilyEquiv K A B).symm.trans (PtSSet.curryEquivLeft.trans PtSSet.plusEquiv)

private theorem chart_parameter {A B : PtSSet.{0}} {K K' : SSet.{0}} (j : K ⟶ K')
    (h : K' ⟶ sHom (L.obj A) (L.obj B)) :
    chart K A B (j ≫ h) = j ≫ chart K' A B h := by
  obtain ⟨f,rfl⟩ := (nativeSpectrumFamilyEquiv K' A B).surjective h
  change PtSSet.plusEquiv (PtSSet.curryEquivLeft (nativeSpectrumFamilyReadLevelZero
    (j ≫ nativeSpectrumFamily f))) = j ≫ PtSSet.plusEquiv
      (PtSSet.curryEquivLeft (nativeSpectrumFamilyReadLevelZero (nativeSpectrumFamily f)))
  rw [nativeSpectrumFamily_parameter, nativeSpectrumFamily_readLevelZero, nativeSpectrumFamily_readLevelZero]
  change PtSSet.plusEquiv (PtSSet.curryEquiv (PtSSet.braidHom A _ ≫ _ ≫ f)) =
    j ≫ PtSSet.plusEquiv (PtSSet.curryEquiv (PtSSet.braidHom A _ ≫ f))
  rw [← Category.assoc, ← braid_parameter j A, Category.assoc, SeqFreeEnr.curryEquiv_naturality_left,
    SeqFreeEnr.plusEquiv_naturality_left]

/-- The small free-zero spectrum mapping object in pointed simplicial coordinates. -/
def nativeFreeZeroMappingIso (A B : PtSSet.{0}) : sHom (L.obj A) (L.obj B) ≅ M A B :=
  Yoneda.ext _ _ (fun f => chart _ A B f) (fun g => (chart _ A B).symm g)
    (fun f => (chart _ A B).symm_apply_apply f) (fun g => (chart _ A B).apply_symm_apply g)
    (fun j f => chart_parameter j f)

theorem nativeFreeZeroMappingIso_family {A B : PtSSet.{0}} {K : SSet.{0}}
    (f : PtSSet.smash (PtSSet.plus.obj K) A ⟶ B) :
    nativeSpectrumFamily f ≫ (nativeFreeZeroMappingIso A B).hom =
      PtSSet.plusEquiv (PtSSet.curryEquivLeft f) := by
  have e := chart_parameter (nativeSpectrumFamily f) (𝟙 _)
  rw [Category.comp_id] at e
  refine e.symm.trans ?_
  exact congrArg (fun g => PtSSet.plusEquiv (PtSSet.curryEquivLeft g)) (nativeSpectrumFamily_readLevelZero f)

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem nativePositiveEnrichedLabel_mappingIso {m q : ℕ} (g : C(simplexParameter q, SM X (m+1))) :
    nativePositiveEnrichedLabel X g ≫ (nativeFreeZeroMappingIso _ _).hom =
      PtSSet.plusEquiv (PtSSet.curryEquivLeft (maySingularPowerFamily X g)) :=
  nativeFreeZeroMappingIso_family _

end StableAdams.EvenPicardSpectrum.MayRectification
