module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.UniverseLift.Basic
import Mathlib.Algebra.Category.Grp.Ulift
import StableAdams.AlgebraicTopology.Spectra.Sequential.UniverseLift.LevelHomotopyGroup
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift

open Spectrum

private abbrev groupUL := AddCommGrpCat.uliftFunctor.{1, 0}

private def stableDiagramULNat (E : Spectrum.{0}) (q : ℤ) :
    (spectrumULObj E).stableDiagram q ⟶ E.stableDiagram q ⋙ groupUL :=
  NatTrans.ofSequence (fun k => AddCommGrpCat.ofHom
    (AddEquiv.ulift.symm.toAddMonoidHom.comp
      (spectrumUL_levelGroupHom E (stableN0 q + k) (stableS0 q + k)).toAdditive)) (fun k => by
    rw [stableDiagram_map_succ, Functor.comp_map, stableDiagram_map_succ]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    have h := DFunLike.congr_fun
      (spectrumUL_levelGroupHom_susp E (stableN0 q + k) (stableS0 q + k)) (Additive.toMul x)
    exact congrArg (fun y => ULift.up (Additive.ofMul y)) h)

private def stableDiagramULIso (E : Spectrum.{0}) (q : ℤ) :
    (spectrumULObj E).stableDiagram q ≅ E.stableDiagram q ⋙ groupUL := by
  letI (k : ℕ) : IsIso ((stableDiagramULNat E q).app k) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    exact ULift.up_bijective.comp
      (spectrumUL_levelGroupHom_bijective E (stableN0 q + k) (stableS0 q + k))
  letI := NatIso.isIso_of_isIso_app (stableDiagramULNat E q)
  exact asIso (stableDiagramULNat E q)

private def stableIsoColimit (E : Spectrum.{0}) (q : ℤ) :
    colimit ((spectrumULObj E).stableDiagram q) ≅ groupUL.obj (colimit (E.stableDiagram q)) :=
  HasColimit.isoOfNatIso (stableDiagramULIso E q) ≪≫
    (preservesColimitIso groupUL (E.stableDiagram q)).symm

def spectrumULStableIso (E : Spectrum.{0}) (q : ℤ) :
    (spectrumULObj E).stableHomotopyGroup q ≅
      AddCommGrpCat.uliftFunctor.{1, 0}.obj (E.stableHomotopyGroup q) :=
  stableIsoColimit E q

private theorem stableDiagramULNat_natural {E F : Spectrum.{0}} (f : E ⟶ F) (q : ℤ) (k : ℕ) :
    (stableDiagramMap (spectrumULMap f) q).app k ≫ (stableDiagramULNat F q).app k =
      (stableDiagramULNat E q).app k ≫ groupUL.map ((stableDiagramMap f q).app k) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  have h := DFunLike.congr_fun
    (spectrumUL_levelGroupHom_natural f (stableN0 q + k) (stableS0 q + k)) (Additive.toMul x)
  exact congrArg (fun y => ULift.up (Additive.ofMul y)) h

@[reassoc]
private theorem spectrumULStableIso_ι (E : Spectrum.{0}) (q : ℤ) (k : ℕ) :
    colimit.ι ((spectrumULObj E).stableDiagram q) k ≫ (stableIsoColimit E q).hom =
      (stableDiagramULNat E q).app k ≫ groupUL.map (colimit.ι (E.stableDiagram q) k) := by
  unfold stableIsoColimit
  rw [Iso.trans_hom, HasColimit.isoOfNatIso_ι_hom_assoc,
    Iso.symm_hom, ι_preservesColimitIso_inv]
  rfl

theorem spectrumULStableIso_natural {E F : Spectrum.{0}} (f : E ⟶ F) (q : ℤ) :
    Spectrum.stableHomotopyGroupMap (spectrumUL.map f) q ≫ (spectrumULStableIso F q).hom =
      (spectrumULStableIso E q).hom ≫
        AddCommGrpCat.uliftFunctor.{1, 0}.map (Spectrum.stableHomotopyGroupMap f q) := by
  change colimMap (stableDiagramMap (spectrumULMap f) q) ≫ (stableIsoColimit F q).hom =
    (stableIsoColimit E q).hom ≫ groupUL.map (colimMap (stableDiagramMap f q))
  apply colimit.hom_ext
  intro k
  simp only [Category.assoc, ι_colimMap_assoc, spectrumULStableIso_ι,
    spectrumULStableIso_ι_assoc]
  rw [← Category.assoc, stableDiagramULNat_natural, Category.assoc]
  have h := (ι_colimMap (stableDiagramMap f q) k).symm
  exact (congrArg (fun g => (stableDiagramULNat E q).app k ≫ groupUL.map g) h).trans
    (congrArg (fun g => (stableDiagramULNat E q).app k ≫ g) (groupUL.map_comp _ _))

theorem spectrumUL_stableWeak {E F : Spectrum.{0}} (f : E ⟶ F)
    (hf : Spectrum.IsStableWeakEquivalence f) :
    Spectrum.IsStableWeakEquivalence (spectrumUL.map f) := by
  intro q
  let iE := spectrumULStableIso E q
  let iF := spectrumULStableIso F q
  have hiE : IsIso iE.hom := iE.isIso_hom
  have hiF : IsIso iF.hom := iF.isIso_hom
  have := hf q
  have hr : IsIso (iE.hom ≫ groupUL.map (stableHomotopyGroupMap f q)) := inferInstance
  have hl : IsIso (Spectrum.stableHomotopyGroupMap (spectrumUL.map f) q ≫ iF.hom) :=
    (congrArg (fun g : (spectrumULObj E).stableHomotopyGroup q ⟶
      groupUL.obj (F.stableHomotopyGroup q) => IsIso g) (spectrumULStableIso_natural f q)).mpr hr
  exact @IsIso.of_isIso_comp_right _ _ _ _ _
    (Spectrum.stableHomotopyGroupMap (spectrumUL.map f) q) iF.hom hiF hl

end StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
