module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.OrderedAction
public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.CofibrantSymmetricSpectra
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Levels
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

local notation "fromPt" => StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed

def pointwiseUnitValue (U : SimplexCategoryᵒᵖ) (x : ULift.{0} Bool) :
    (𝟙_ PointedSSet.{0}).right.obj U :=
  if x.down then PointedSSet.tensorUnitSimplex U else (𝟙_ PointedSSet.{0}).point U

def pointwiseUnitMap :
    (fromPt).obj (ptS0 : PtSSet.{0}) ⟶ 𝟙_ PointedSSet.{0} :=
  Under.homMk
    { app U := TypeCat.ofHom (pointwiseUnitValue U)
      naturality U V θ := by
        apply ConcreteCategory.hom_ext
        intro x
        change pointwiseUnitValue V x = (𝟙_ PointedSSet.{0}).right.map θ (pointwiseUnitValue U x)
        rcases (show ULift.{0} Bool from x) with ⟨b⟩
        cases b
        · exact ((𝟙_ PointedSSet.{0}).map_point θ).symm
        · exact (PointedSSet.map_tensorUnitSimplex θ).symm }
    (by ext U x; rfl)

instance : IsIso pointwiseUnitMap := by
  let : IsIso ((Under.forget (Δ[0] : SSet.{0})).map pointwiseUnitMap) := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro U
    apply (isIso_iff_bijective _).2
    change Function.Bijective (pointwiseUnitValue U)
    constructor
    · rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ h <;>
        simp_all [pointwiseUnitValue, PointedSSet.tensorUnitSimplex_ne_point U,
          (PointedSSet.tensorUnitSimplex_ne_point U).symm]
    · intro x
      rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex x with h | h
      · exact ⟨⟨false⟩, h.symm⟩
      · exact ⟨⟨true⟩, h.symm⟩
  exact isIso_of_reflects_iso pointwiseUnitMap (Under.forget _)

abbrev symmetricSuspension : PointedSSet.{0} ⥤ CofSp :=
  ObjectProperty.lift IsCof (freeSpectrum 0) (fun K ↦ free_cof_initial 0 K)

abbrev asCofSpectrum (X : PtSSet.{0}) : CofSp := symmetricSuspension.obj ((fromPt).obj X)

def pointwiseTensorIso (X Y : PtSSet.{0}) :
    (fromPt).obj X ⊗ (fromPt).obj Y ≅ (fromPt).obj (smash X Y) :=
  PointedSSet.unitIso.app _ ≪≫ (fromPt).mapIso
    ((smashCmpIso ((fromPt).obj X) ((fromPt).obj Y)).symm ≪≫
      StableAdams.SectionedFibrationClassification.SymSp.smashMapIso (PointedSSet.counitIso.app X)
        (PointedSSet.counitIso.app Y))

def symmetricSuspensionUnit : 𝟙_ CofSp ≅ symmetricSuspension.obj (𝟙_ PointedSSet.{0}) :=
  IsCof.isoMk (Functor.Monoidal.εIso (freeSpectrum 0))

def symmetricSuspensionTensor (X Y : PointedSSet.{0}) :
    symmetricSuspension.obj X ⊗ symmetricSuspension.obj Y ≅ symmetricSuspension.obj (X ⊗ Y) :=
  IsCof.isoMk (Functor.Monoidal.μIso (freeSpectrum 0) X Y)

def asCofSpectrumSmash (X Y : PtSSet.{0}) :
    asCofSpectrum X ⊗ asCofSpectrum Y ≅ asCofSpectrum (smash X Y) :=
  symmetricSuspensionTensor _ _ ≪≫ symmetricSuspension.mapIso (pointwiseTensorIso X Y)

def orderedSpectrum : List PtSSet.{0} → CofSp :=
  List.foldr (fun X Y ↦ asCofSpectrum X ⊗ Y) (𝟙_ CofSp)

def orderedSpectrumIso : (xs : List PtSSet.{0}) → orderedSpectrum xs ≅ asCofSpectrum (orderedTensor xs) :=
  List.rec (motive := fun xs ↦ orderedSpectrum xs ≅ asCofSpectrum (orderedTensor xs))
    (symmetricSuspensionUnit ≪≫ symmetricSuspension.mapIso (asIso pointwiseUnitMap).symm)
    (fun X xs e ↦ MonoidalCategory.whiskerLeftIso (asCofSpectrum X) e ≪≫
      asCofSpectrumSmash X (orderedTensor xs))

/-- The actual level-zero suspension of the common-parameter ordered map. -/
def cofibrantOrderedAction {L : SSet.{0}} {xs : List PtSSet.{0}} {C : PtSSet.{0}}
    (F : smash (plus.obj L) (orderedTensor xs) ⟶ C) :
    orderedSpectrum (xs.map (ptCotensor L)) ⟶ asCofSpectrum (ptCotensor L C) :=
  (orderedSpectrumIso (xs.map (ptCotensor L))).hom ≫
    symmetricSuspension.map ((fromPt).map (orderedAction F))

end StableAdams.EvenPicardSpectrum.MayRectification
