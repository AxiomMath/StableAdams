module

public import StableAdams.AlgebraicTopology.AdamsConjecture.Statement
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.Classifier
import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.SourceBarComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.StableEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.EvenDegree
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.EtaleHomotopyType
open StableAdams.EtaleHomotopyType.Straighten StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.SequentialDerivedCoequalizer StableAdams.SectionedFibrationClassification.CBar

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "Bfrac" => arithmeticFractureBGL p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
  (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "Bcl" => PLoc.componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet)) analyticBaseVertex)
local notation "sphere" => singularLocalTwoSphere p
local notation "sec" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq

theorem homotopyOrbitJ_rawRestriction :
    homotopyOrbitInclusion (fractureAdamsOperation p q) ≫ homotopyOrbitJ p q hpq =
      stableMayClassifier Bfrac sphere sec ≫ mayToEvenPicardHo p := by
  have restriction := congrArg ((markedSelectedIso p q hpq).hom ≫ ·)
    (originalJMarkedMayPhi_selected_base p q hpq)
  rw [originalJSelectedCorrectedBarIso_eq_markedSelectedIso_zeroSectionToZeroRigidBarIso] at restriction
  change (markedSelectedIso p q hpq).hom ≫
    ((markedSelectedIso p q hpq).inv ≫ _) ≫ _ =
    (markedSelectedIso p q hpq).hom ≫
      ((markedSelectedIso p q hpq).inv ≫ _) ≫ _ at restriction
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at restriction
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ mayToEvenPicardHo p) restriction)

/-- Restrict the original orbit classifier through any admitted source marking. -/
theorem homotopyOrbitJ_admittedRestriction {e} (he : IsZeroSectionZigzag Bfrac Bcl e) :
    homotopyOrbitInclusionOfIso (fractureAdamsOperation p q) (fractureToKuIso p q e) ≫
      homotopyOrbitJ p q hpq = stableJ p q hpq := by
  apply (cancel_epi (fractureToKuIso p q e).hom).1
  rw [← Category.assoc, homotopyOrbitInclusionOfIso_iso, fractureToKuIso_hom_stableJ p q hpq he]
  exact homotopyOrbitJ_rawRestriction p q hpq

theorem plac_target_iff_namedOrbit_coordinate :
    StableAdamsConjectureFor p q hpq ↔
      picardPiOneUnitCoordinate (unit_mayUnitVertex p) (StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap (evenPicardToPicard p) 1
        (stableHomotopyGroupHoMap 1 (homotopyOrbitJ p q hpq) (homotopyOrbitPiOneGenerator p q hpq))) =
        primeLocalUnit p q hpq := by
  refine ⟨fun target => target.2.2.2.2, fun coordinate => ?_⟩
  obtain ⟨e, he, _⟩ := classicalRow_classifier p q hpq sec
  refine ⟨⟨e, he⟩,
    ⟨exists_compactifiedGL_zigzag p q hpq, fun _ he ↦ stableJ_eq_compactifiedGLJ p q hpq he,
      fun grade ↦ rankBaseToKuZeroSpace_stableJ p q hpq (stableJ p q hpq) rfl grade,
      unaryJClassifiesBorelBundle p q hpq⟩,
    fun f hf => ?_,
    ⟨kuOrbitRankEquivClosed p q hpq, kuOrbitRankEquivClosed_generator p q hpq⟩, coordinate⟩
  have restriction := homotopyOrbitJ_admittedRestriction p q hpq hf
  refine ⟨?_, restriction⟩
  conv_lhs => rw [← restriction, ← Category.assoc, homotopyOrbitInclusionOfIso_adams]
  exact restriction

include hpq in
theorem namedObjectsFor : NamedObjectsFor p q :=
  ⟨StableAdams.EvenPicardSpectrum.MayRectification.rectifiedMayToEvenPicard_weak p,
    fun e _ n x ↦ placConjAdams_nonnegativeEven p q hpq (fractureToKuIso p q e) n x⟩

end StableAdams.PLocalStableAdamsConjecture
