module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.FractureTorusToCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.GammaMappingCylinder.PiOne
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.FractureTorusToCylinder
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.ZigzagOrbitMap

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.SectionedFibrationClassification.CBar StableAdams.SequentialDerivedCoequalizer StableAdams.PLocalStableAdamsConjecture.LeftLegTrace

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option quotPrecheck false

open private originalAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
open private gammaSpec singMap spaceHo from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.FractureTorusToCylinder
open private zeroSSet from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ
open private representative_into_kan from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "adams" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "bar" => rfZeroRigidBarGamma Bpre X hR
local notation "m" => rfZeroRigidBarGammaAdams Bpre adams X hR hA
local notation "f" => originalAdams p q
local notation "s" => singAdams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "u" => uB (RF.obj Bpre).X.zeroGamma
local notation "hu" => uB_adams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "v" => rfZeroRigidBarGammaEval Bpre X hR
local notation "hv" => original_rf_zero_gamma_eval_adams Bpre adams X hR hA
local notation "Rf" => rfPairHom p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "Rc" => barPairHom p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) X hR hA
local notation "calU" => GammaSpace.nablaMap (cylMap f s u hu)
local notation "calV" => GammaSpace.nablaMap (cylMap m s v hv)
local notation "V" => derivedFunctor.map Rc
local notation "C" => (gammaCylinder (𝟙 bar) m).nabla

private def barOrbitEvaluationIso :=
  Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences V
    (barPairHom_weak p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) X hR hA)

private def correctedGammaEvaluationIso :=
  (endomorphismDerivedIso m Ho) ≪≫ barOrbitEvaluationIso p q hpq ≪≫
    (endomorphismDerivedIso s Ho).symm

private theorem correctedGammaEvaluationIso_hom :
    (correctedGammaEvaluationIso p q hpq).hom = Ho.map calV := by
  let d := endomorphismDerivedIso s Ho
  apply (cancel_mono d.hom).1
  change ((endomorphismDerivedIso m Ho).hom ≫ ((barOrbitEvaluationIso p q hpq).hom ≫ d.inv)) ≫
    d.hom = Ho.map calV ≫ d.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (endomorphismDerivedIso_natural m Ho s v hv).symm

/-- The comparison of the original and corrected Γ pushouts through their actual
common singular Γ pushout. The backward leg is the evaluated corrected bar. -/
def placOriginalGammaCylinderToCorrected : Ho.obj (gammaSpec p q) ⟶ Ho.obj C :=
  Ho.map calU ≫ (correctedGammaEvaluationIso p q hpq).inv

/-- The Γ comparison is over the two actual interval-pushout maps into the singular model. -/
theorem placOriginalGammaCylinderToCorrected_evaluation :
    placOriginalGammaCylinderToCorrected p q hpq ≫ Ho.map calV = Ho.map calU := by
  rw [← correctedGammaEvaluationIso_hom p q hpq, placOriginalGammaCylinderToCorrected,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The same full-cylinder comparison agrees with the fixed derived orbit comparison. -/
theorem placOriginalGammaCylinderToCorrected_derived :
    (endomorphismDerivedIso f Ho).hom ≫ (placNamedOrbitToGammaCylinderIso p q hpq).hom =
      placOriginalGammaCylinderToCorrected p q hpq := by
  let D := endomorphismDerivedIso m Ho
  let S := endomorphismDerivedIso s Ho
  let J := jOrbitIsoConcrete p q hpq
  let JV := barOrbitEvaluationIso p q hpq
  apply (cancel_mono (D.hom ≫ JV.hom)).1
  have h := endomorphismDerivedIso_natural m Ho s v hv
  change Ho.map calV ≫ S.hom = D.hom ≫ JV.hom at h
  have hU := endomorphismDerivedIso_natural f Ho s u hu
  change Ho.map calU ≫ S.hom = (endomorphismDerivedIso f Ho).hom ≫ Ho.map (derivedFunctor.map Rf) at hU
  have hJ : J.hom ≫ JV.hom = Ho.map (derivedFunctor.map Rf) :=
    jOrbitIso_hom_bar p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) X hR hA
  calc
    _ = (endomorphismDerivedIso f Ho).hom ≫ J.hom ≫ D.inv ≫ D.hom ≫ JV.hom := by
      simp only [placNamedOrbitToGammaCylinderIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
      rfl
    _ = (endomorphismDerivedIso f Ho).hom ≫ Ho.map (derivedFunctor.map Rf) := by
      rw [Iso.inv_hom_id_assoc]
      exact congrArg ((endomorphismDerivedIso f Ho).hom ≫ ·) hJ
    _ = _ := by
      rw [← hU, ← h, ← Category.assoc, placOriginalGammaCylinderToCorrected_evaluation]

end StableAdams.PLocalStableAdamsConjecture
