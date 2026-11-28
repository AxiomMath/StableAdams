module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardUnitCoordinate
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardUnitCoordinate
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
import all StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardMap
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.MappingCylinderComparison

@[expose] public section

open CategoryTheory HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

open private RealZero qTrace_map qTrace_homotopy realizedRightInverse from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardUnitCoordinate
open private representative_into_kan from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
open private realized_homotopy from StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
open private spaceHo from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare
open private zeroSSet from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ

private theorem strict_zero_representative {E F : Spectrum.{1}} (f : E ⟶ F) :
    spaceHo.map (zeroSSet.map f) = (derivedZeroSpaceFacIso.app E).inv ≫
      derivedZeroSpace.map (Ho.map f) ≫ (derivedZeroSpaceFacIso.app F).hom := by
  rw [derivedZeroSpace_map]
  simp only [Category.assoc]
  change _ = (derivedZeroSpaceFacIso.app E).inv ≫ (derivedZeroSpaceFacIso.app E).hom ≫
    spaceHo.map (zeroSSet.map f) ≫ (derivedZeroSpaceFacIso.app F).inv ≫
    (derivedZeroSpaceFacIso.app F).hom
  rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

private def realize_localized_eq {A B : SSet.{1}} [SSet.KanComplex B] {f g : A ⟶ B}
    (h : spaceHo.map f = spaceHo.map g) :
    (SSet.toTop.map f).hom.Homotopy (SSet.toTop.map g).hom :=
  (realized_homotopy ((StableAdams.EtaleHomotopyType.homotopy_of_toHo_map_eq h :
    Nonempty (SSet.Homotopy f g)).some)).some

/-- Ordinary based traces of any actual Kan Q zero representative agree with the corresponding stable map. -/
theorem placQZeroTrace_of_simplicial {E F : Spectrum.{1}} (f : Ho.obj E ⟶ Ho.obj F)
    (u : zeroSSet.obj E ⟶ zeroSSet.obj F)
    (h : spaceHo.map u = (derivedZeroSpaceFacIso.app E).inv ≫ derivedZeroSpace.map f ≫
      (derivedZeroSpaceFacIso.app F).hom)
    (x : RealZero E.qSpectrum) (l : FundamentalGroup _ x) :
    Multiplicative.toAdd (placQZeroTrace F _
      (FundamentalGroup.map (SSet.toTop.map u).hom x l)) =
      stableHomotopyGroupHoMap 1 f (Multiplicative.toAdd (placQZeroTrace E x l)) := by
  let R : Stable.{1} := CofibrantObject.HoCat.resolutionObj (C := Stable.{1}) E
  let r : (R : Spectrum.{1}) ⟶ E := CofibrantObject.HoCat.pResolutionObj (C := Stable.{1}) E
  let r₀ := zeroSSet.map r
  have hr : IsStableWeakEquivalence r :=
    (StableDerivedMappingSpace.stable_weak_iff r).1 ((weakEquivalence_iff (C := Stable.{1}) r).1 inferInstance)
  let rIso := Localization.isoOfHom spaceHo SSetW.weakEquivalences r₀
    (((TwoSidedGrothendieckInvariance.isStableWeak_iff_isLevelWeak_qMap r).1 hr) 0)
  let _ : SSet.KanComplex (zeroSSet.obj R) := (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy (R : Spectrum.{1})).1 0
  let _ : SSet.KanComplex (zeroSSet.obj E) := (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy E).1 0
  let aRep := representative_into_kan (Y := zeroSSet.obj R) rIso.inv
  let a := aRep.choose
  have ha : spaceHo.map a = rIso.inv := aRep.choose_spec
  let j := F.qUnitHom
  let j₀ := zeroSSet.map j
  let _ : IsFibrant (C := Stable.{1}) (F.qSpectrum : Stable.{1}) := (SequentialStableModelStructure.isFibrant_stable_iff _).2
    ⟨(OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy F).2, (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy F).1⟩
  obtain ⟨s, hs⟩ := stableHomotopyGroupMap_surjective_on_cofibrant_fibrant R (F.qSpectrum : Stable.{1})
    (Ho.map r ≫ f ≫ Ho.map j)
  let s₀ := zeroSSet.map s
  have hs₀ : spaceHo.map (r₀ ≫ u ≫ j₀) = spaceHo.map s₀ := by
    rw [Functor.map_comp, Functor.map_comp, h, strict_zero_representative r,
      strict_zero_representative j, strict_zero_representative s, hs]
    simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  have hcomp : spaceHo.map (u ≫ j₀) = spaceHo.map (a ≫ s₀) := by
    rw [spaceHo.map_comp a s₀, ← hs₀, spaceHo.map_comp r₀ (u ≫ j₀), ha]
    change _ = rIso.inv ≫ rIso.hom ≫ spaceHo.map (u ≫ j₀)
    rw [Iso.inv_hom_id_assoc]
  let _ : SSet.KanComplex (zeroSSet.obj F.qSpectrum) := (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy F.qSpectrum).1 0
  have H := realize_localized_eq hcomp
  rw [SSet.toTop.map_comp, SSet.toTop.map_comp] at H
  let uR : C(RealZero E.qSpectrum, RealZero F.qSpectrum) := (SSet.toTop.map u).hom
  let aR : C(RealZero E.qSpectrum, RealZero (R : Spectrum.{1}).qSpectrum) := (SSet.toTop.map a).hom
  let J := realizedSpectrumMap (qMapHom j)
  let S := realizedSpectrumMap (qMapHom s)
  have hTrace := congrArg Multiplicative.toAdd (qTrace_homotopy F.qSpectrum H x l)
  change Multiplicative.toAdd (placQZeroTrace F.qSpectrum _
      (FundamentalGroup.map (J.comp uR) x l)) =
    Multiplicative.toAdd (placQZeroTrace F.qSpectrum _
      (FundamentalGroup.map (S.comp aR) x l)) at hTrace
  rw [FundamentalGroup.map_comp J uR x, FundamentalGroup.map_comp S aR x] at hTrace
  change Multiplicative.toAdd (placQZeroTrace F.qSpectrum _
      (FundamentalGroup.map J (uR x) (FundamentalGroup.map uR x l))) =
    Multiplicative.toAdd (placQZeroTrace F.qSpectrum _
      (FundamentalGroup.map S (aR x) (FundamentalGroup.map aR x l))) at hTrace
  rw [qTrace_map j, qTrace_map s] at hTrace
  let lR := FundamentalGroup.map aR x l
  let cR := Multiplicative.toAdd (placQZeroTrace (R : Spectrum.{1}) (aR x) lR)
  have hBack := qTrace_homotopy E (realizedRightInverse r₀ a rIso rfl ha) x l
  let rR := realizedSpectrumMap (qMapHom r)
  change placQZeroTrace E _ (FundamentalGroup.map (rR.comp aR) x l) =
    placQZeroTrace E x (FundamentalGroup.map (ContinuousMap.id _) x l) at hBack
  rw [FundamentalGroup.map_comp rR aR x, FundamentalGroup.map_id] at hBack
  have hrTrace : stableHomotopyGroupMap r 1 cR = Multiplicative.toAdd (placQZeroTrace E x l) :=
    (qTrace_map r (aR x) lR).symm.trans (congrArg Multiplicative.toAdd hBack)
  have hsTrace := ConcreteCategory.congr_hom (congrArg (stableHomotopyGroupHoMap 1) hs) cR
  rw [stableHomotopyGroupHoMap_comp, ConcreteCategory.comp_apply, stableHomotopyGroupHoMap_comp, ConcreteCategory.comp_apply,
    stableHomotopyGroupHoMap_ofSpectrumMap, stableHomotopyGroupHoMap_ofSpectrumMap, stableHomotopyGroupHoMap_ofSpectrumMap, hrTrace] at hsTrace
  apply (replacementStableEquiv F).injective
  exact hTrace.trans hsTrace

open private qZeroSSet from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
open private original from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardMap

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "a" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "Z" => rfZeroRigidBarGamma Bpre X hR
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR hA
local notation "C" => gammaCylinder (𝟙 Z) m
local notation "U" => placGammaCylinderOmegaToOriginalOrbitSimplicial p q hpq

end StableAdams.PLocalStableAdamsConjecture
