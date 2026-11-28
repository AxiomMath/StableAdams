module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.FamilyLeftInverse
import all StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.TypeStar

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal StableAdams.SmashingLocalization.symSimplicial CategoryTheory.eHomEquiv

open CategoryTheory MonoidalCategory SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SmashingLocalization

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private suspensionPlusIso from StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
attribute [local instance] symSimplicial
private abbrev L := Lfree 0
private abbrev E := evSpectrum 0 ⋙ PointedSSet.toSimplicialPointed

private theorem readFree_injective (A B : PtSSet.{0}) :
    Function.Injective (E.map : (L.obj A ⟶ L.obj B) → _) := by
  intro f g h
  apply ((adjN 0).homEquiv A (L.obj B)).injective
  simp only [Adjunction.homEquiv_unit]
  exact congrArg ((adjN 0).unit.app A ≫ ·) h

private theorem braid_injective (A B C : PtSSet.{0}) :
    Function.Injective (fun f : PtSSet.smash A B ⟶ C => PtSSet.braidHom B A ≫ f) := by
  intro f g h
  simpa only [PtSSet.braidHom_braidHom_assoc] using congrArg (PtSSet.braidHom A B ≫ ·) h

private theorem stripChart {C : Type*} [Category* C] {P Q R S : C}
    (a : P ≅ Q) (b : R ≅ S) :
    Function.Injective (fun f : Q ⟶ R => a.hom ≫ f ≫ b.hom) := by
  intro f g e
  exact (cancel_mono b.hom).mp ((cancel_epi a.hom).mp e)

private theorem stripTensor {C : Type*} [Category* C] {P Q R S : C}
    (a : P ≅ Q) (b : Q ≅ R) :
    Function.Injective (fun f : R ⟶ S => a.hom ≫ b.hom ≫ f) := by
  intro f g e
  exact (cancel_epi b.hom).mp ((cancel_epi a.hom).mp e)

set_option backward.isDefEq.respectTransparency false in
theorem nativeSpectrumFamilyReadLevelZero_injective (K : SSet.{0}) (A B : PtSSet.{0}) :
    Function.Injective (nativeSpectrumFamilyReadLevelZero (K := K) (A := A) (B := B)) := by
  let P := PtSSet.plus.obj K
  let S := PtSSet.smash A P
  let c := VEnr.kap 0 A K
  let i := whiskerLeftIso (L.obj A) (suspensionPlusIso.app K)
  have t := stripTensor (S := L.obj B) c.symm i.symm
  have a := stripChart (nativeSuspendedLevelZeroIso S).symm (nativeSuspendedLevelZeroIso B)
  have j := (adjS.homEquiv (X₁ := L.obj A) (X₂ := K) (X₃ := L.obj B)).symm.injective
  exact (braid_injective A P B).comp (a.comp ((readFree_injective S B).comp (t.comp j)))

/-- Every parameterized map between the two free-zero spectra has a unique pointed family. -/
def nativeSpectrumFamilyEquiv (K : SSet.{0}) (A B : PtSSet.{0}) :
    (PtSSet.smash (PtSSet.plus.obj K) A ⟶ B) ≃ (K ⟶ sHom (L.obj A) (L.obj B)) where
  toFun := nativeSpectrumFamily
  invFun := nativeSpectrumFamilyReadLevelZero
  left_inv := nativeSpectrumFamily_readLevelZero
  right_inv h := nativeSpectrumFamilyReadLevelZero_injective K A B (nativeSpectrumFamily_readLevelZero (nativeSpectrumFamilyReadLevelZero h))

end StableAdams.EvenPicardSpectrum.MayRectification
