module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.LoopComponents
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLoopNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

set_option maxHeartbeats 600000

noncomputable section

namespace StableAdams.EilenbergMacLanePiZero

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.Qs
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtTop StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement

attribute [-instance] CategoryTheory.catToReflQuiver

def loopPoint (m : ℕ) (Z : PointedSSet.{0})
    (f : 𝟙_ PointedSSet.{0} ⟶ (pLoopF m).obj Z) :
    ZerothHomotopy ((iterLoopFunctor m).obj (rp (PointedSSet.toSimplicialPointed.obj Z))).X :=
  loopComponents m (PointedSSet.toSimplicialPointed.obj Z)
    (SSet.mapπ₀ (PtSSet.toSSet.map (Th m Z)) (SSet.π₀.mk (vertU f)))

theorem Th_structure (E : SymmetricSpectrum) (n m : ℕ) :
    PointedSSet.toSimplicialPointed.map ((pLoopF m).map (adjStruct E n)) ≫
      Th (m + 1) ((evSpectrum (n + 1)).obj E) =
    Th m ((evSpectrum n).obj E) ≫
      inLoopMap m (PtSSet.curryEquiv ((forgetSeq.obj E).σ n)) := by
  change PointedSSet.toSimplicialPointed.map ((pLoopF m).map (adjStruct E n)) ≫
      (Th m (Ωs.obj ((evSpectrum (n + 1)).obj E)) ≫
        inLoopMap m (thetaP ((evSpectrum (n + 1)).obj E))) = _
  rw [← Category.assoc, Th_natural, Category.assoc, ← inLoopMap_comp, adjStruct_thetaP]
  rfl

theorem loopPoint_structure (E : SymmetricSpectrum) (n m : ℕ)
    (f : 𝟙_ PointedSSet.{0} ⟶ (pLoopF m).obj ((evSpectrum n).obj E)) :
    loopPoint (m + 1) ((evSpectrum (n + 1)).obj E)
      (f ≫ (pLoopF m).map (adjStruct E n)) =
    zerothMap ((iterLoopFunctor m).map ((forgetSeq.obj E).alphaHom n)).f
      (loopPoint m ((evSpectrum n).obj E) f) := by
  have h := mapπ₀_square (map_square PtSSet.toSSet (Th_structure E n m))
    (SSet.π₀.mk (vertU f))
  have hv :
      SSet.π₀.mk (vertU (f ≫ (pLoopF m).map (adjStruct E n))) =
    SSet.mapπ₀ (PtSSet.toSSet.map
      (PointedSSet.toSimplicialPointed.map ((pLoopF m).map (adjStruct E n))))
        (SSet.π₀.mk (vertU f)) := by
    erw [SSet.mapπ₀_mk]
    rfl
  exact (congrArg (fun y ↦ loopComponents (m + 1) _
    (SSet.mapπ₀ (PtSSet.toSSet.map (Th (m + 1) ((evSpectrum (n + 1)).obj E))) y)) hv).trans
    ((congrArg (loopComponents (m + 1) _) h).trans
      (loopComponents_transition (forgetSeq.obj E) n m _))

theorem loopPoint_zero (Z : PointedSSet.{0}) (f : 𝟙_ PointedSSet.{0} ⟶ Z) :
    loopPoint 0 Z f = ZerothHomotopy.mk (RealizationPiZero.vertex (vertU f)) := by
  change singularPiZeroEquiv _
    (SSet.mapπ₀ (singSSetIso _).hom
      (SSet.mapπ₀ (PtSSet.toSSet.map (uK (PointedSSet.toSimplicialPointed.obj Z)))
        (SSet.mapπ₀ (PtSSet.toSSet.map (𝟙 _)) (SSet.π₀.mk (vertU f))))) = _
  rw [CategoryTheory.Functor.map_id, SSet.mapπ₀_id_apply]
  erw [SSet.mapπ₀_mk, singularPiZeroEquiv_mk]
  rw [toSSet_map_uK]
  rfl

end StableAdams.EilenbergMacLanePiZero
