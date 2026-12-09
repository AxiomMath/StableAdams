module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.SimplicialLoopTowerIso
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.SequentialColimit
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.Level
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `R = [F_1C, -]` preserves sequential colimits

* `thetaNat`: `Map_*(C, -) ⋙ U ≅ U ⋙ M(C, -)` (the pointed `theta`, `thetaP`, natural);
* `ihomC_preserves`: `Map_*(C, -)` on pointed simplicial sets preserves `ℕ`-colimits (`M(C, -)`
  does, transported through the equivalence `U`);
* **`R_preserves`**: `R` preserves `ℕ`-colimits of symmetric spectra (levelwise detection
  `isColimit_iff_levelwise`, `cotLevelIso 1 C n : R ⋙ ev_n ≅ ev_{1+n} ⋙ Map_*(C, -)`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.RColim

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "C" => PointedSSet.circle

/-- A natural isomorphism of composites from nested components (generic). -/
def compIso {A B B' D : Type*} [Category A] [Category B] [Category B'] [Category D]
    (F : A ⥤ B) (G : B ⥤ D) (K : A ⥤ B') (H : B' ⥤ D) (e : ∀ X, G.obj (F.obj X) ≅ H.obj (K.obj X))
    (he : ∀ {X Y} (f : X ⟶ Y), G.map (F.map f) ≫ (e Y).hom = (e X).hom ≫ H.map (K.map f)) :
    F ⋙ G ≅ K ⋙ H :=
  NatIso.ofComponents e he

/-- A composite preserving a colimit carries it to a colimit, nested form (generic). -/
def compMapColim {J A B D : Type*} [Category J] [Category A] [Category B] [Category D]
    {K : J ⥤ A} (F : A ⥤ B) (G : B ⥤ D) [PreservesColimit K (F ⋙ G)] {c : Cocone K}
    (hc : IsColimit c) : IsColimit (G.mapCocone (F.mapCocone c)) :=
  isColimitOfPreserves (F ⋙ G) hc

/-- The pointed `theta` (`thetaP`) as an isomorphism. -/
def thetaIso (X : PointedSSet.{0}) : PointedSSet.toSimplicialPointed.obj (Ωs.obj X) ≅
    PtSSet.loop (PointedSSet.toSimplicialPointed.obj X) :=
  ⟨thetaP X, thetaPInv X, StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.ptSSet_hom_ext (by
      rw [Functor.map_comp, CategoryTheory.Functor.map_id]; exact theta_thetaInv X),
    StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.ptSSet_hom_ext (by
      rw [Functor.map_comp, CategoryTheory.Functor.map_id]; exact thetaInv_theta X)⟩

/-- `Map_*(C, -) ⋙ U ≅ U ⋙ M(C, -)`. -/
def thetaNat : Ωs ⋙ PointedSSet.toSimplicialPointed ≅
    PointedSSet.toSimplicialPointed ⋙ PtSSet.mapFunctor ptCircle :=
  compIso Ωs PointedSSet.toSimplicialPointed PointedSSet.toSimplicialPointed (PtSSet.mapFunctor ptCircle)
    thetaIso (fun g => thetaP_natural g)

instance ihomC_preserves : PreservesColimitsOfShape ℕ (ihom C) := by
  have h1 : PreservesColimitsOfShape ℕ (PointedSSet.toSimplicialPointed ⋙ PtSSet.mapFunctor ptCircle) :=
    inferInstance
  have h2 : PreservesColimitsOfShape ℕ (Ωs ⋙ PointedSSet.toSimplicialPointed) :=
    preservesColimitsOfShape_of_natIso thetaNat.symm
  have : ReflectsColimitsOfShape ℕ PointedSSet.toSimplicialPointed.{0} :=
    inferInstanceAs (ReflectsColimitsOfShape ℕ PointedSSet.simplicialPointedEquivalence.functor)
  exact preservesColimitsOfShape_of_reflects_of_preserves (ihom C) PointedSSet.toSimplicialPointed

/-- **`R` preserves sequential colimits.** -/
instance R_ev_preserves (n : ℕ) : PreservesColimitsOfShape ℕ (ihom F1C ⋙ evSpectrum n) :=
  preservesColimitsOfShape_of_natIso (cotLevelIso 1 C n).symm

instance R_preserves : PreservesColimitsOfShape ℕ (ihom F1C) where
  preservesColimit {F} := by
    refine preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F) ?_
    refine ((isColimit_iff_levelwise _).2 fun n => ?_).some
    exact ⟨compMapColim (ihom F1C) (evSpectrum n) (colimit.isColimit F)⟩

end StableAdams.ConnectiveComplexKTheory.SymStab.RColim
