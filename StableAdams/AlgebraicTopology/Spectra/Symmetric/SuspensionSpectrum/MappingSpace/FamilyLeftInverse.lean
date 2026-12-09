module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.SuspensionLevelZero
import all StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
import all StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.SuspensionLevelZero
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.EnrichedAdjunction.FreeSummandComparison
import Batteries.Tactic.OpenPrivate

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal StableAdams.SmashingLocalization.symSimplicial CategoryTheory.eHomEquiv

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SmashingLocalization
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SectionedFibrationClassification.CBar

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private suspensionPlusIso suspendedTensorFamily from StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
open private levelZero_square from StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.SuspensionLevelZero
attribute [local instance] symSimplicial
private abbrev L := Lfree 0
private abbrev E := evSpectrum 0 ⋙ PointedSSet.toSimplicialPointed

/-- Recover a pointed parameter family by taking the tensor adjoint and evaluating at level zero. -/
def nativeSpectrumFamilyReadLevelZero {K : SSet.{0}} {A B : PtSSet.{0}}
    (h : K ⟶ sHom (L.obj A) (L.obj B)) : PtSSet.smash (PtSSet.plus.obj K) A ⟶ B :=
  PtSSet.braidHom _ _ ≫ (nativeSuspendedLevelZeroIso _).inv ≫ E.map
    ((VEnr.kap 0 A K).inv ≫ (L.obj A ◁ suspensionPlusIso.inv.app K) ≫
      (adjS.homEquiv (X₂ := K)).symm h) ≫ (nativeSuspendedLevelZeroIso B).hom

set_option backward.isDefEq.respectTransparency false in
theorem nativeSpectrumFamily_readLevelZero {K : SSet.{0}} {A B : PtSSet.{0}}
    (f : PtSSet.smash (PtSSet.plus.obj K) A ⟶ B) :
    nativeSpectrumFamilyReadLevelZero (nativeSpectrumFamily f) = f := by
  unfold nativeSpectrumFamilyReadLevelZero nativeSpectrumFamily
  rw [Equiv.symm_apply_apply]
  unfold suspendedTensorFamily
  let i := whiskerLeftIso (L.obj A) (suspensionPlusIso.app K)
  let c := VEnr.kap 0 A K
  let b := L.map (PtSSet.braidHom A _ ≫ f)
  have h : c.inv ≫ i.inv ≫ i.hom ≫ c.hom ≫ b = b := by
    rw [i.inv_hom_id_assoc, c.inv_hom_id_assoc]
  let read (w : L.obj (PtSSet.smash A (PtSSet.plus.obj K)) ⟶ L.obj B) :=
    PtSSet.braidHom (PtSSet.plus.obj K) A ≫ (nativeSuspendedLevelZeroIso _).inv ≫
      E.map w ≫ (nativeSuspendedLevelZeroIso B).hom
  refine (congrArg read h).trans ?_
  dsimp only [read, b]
  rw [show E.map (L.map (PtSSet.braidHom A _ ≫ f)) ≫ _ = _ from levelZero_square _]
  simp only [Iso.inv_hom_id_assoc, PtSSet.braidHom_braidHom_assoc]

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

end StableAdams.EvenPicardSpectrum.MayRectification
