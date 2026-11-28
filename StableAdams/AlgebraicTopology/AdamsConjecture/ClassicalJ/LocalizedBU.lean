module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.GroupCompletion
public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
public import StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.EvenPicard
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "ClassicalRow" => componentwisePLocalization p (StableAdams.ArithmeticFractureSquare.SerreLocal.AGL analyticBaseVertex)
local notation "Sphere" => singularLocalTwoSphere p
local notation "sectioned" =>
  isSectioned_reedyFibrant_localizedBGL p q hpq (isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq)
local notation "ClassicalBar" => rfZeroRigidBarGamma ClassicalRow Sphere sectioned
local notation "barSpecial" => classicalJCorrectedZero_isSpecial p q hpq
local notation "maySpecial" => classicalJMayZero_isSpecial p

/-- The completed classical classifier transported to the localized virtual unitary source. -/
def classicalJVirtualSpectrum : Ho.obj (kuRankLocalVirtual p) ⟶ Ho.obj (evenPicardSpectrum p) :=
  (kuRankLocalVirtualIso p).inv ≫ (kuIsoLocalizedBGL p).hom ≫
    (zeroSectionToZeroRigidBarIso ClassicalRow Sphere sectioned).hom ≫
    (classicalJSegalCompletionIso (srcSp ClassicalBar barSpecial)).hom ≫
    Ho.map (nablaFunctor.map
      (rfZeroRigidBarMayClassifier_groupCompletion ClassicalRow Sphere sectioned barSpecial maySpecial).hom) ≫
    (classicalJSegalCompletionIso (srcSp (mayZero Sphere) maySpecial)).inv ≫ mayToEvenPicardHo p

local notation "ClassicalMap" =>
  (kuIsoLocalizedBGL p).hom ≫ stableMayClassifier ClassicalRow Sphere sectioned ≫ mayToEvenPicardHo p

/-- The stabilized classical composite is the classifier on the actual virtual spectrum. -/
theorem classicalRowJ_eq_virtualClassifier
    (j : Ho.obj (kuLocalRankPullback p : Spectrum.{1}) ⟶ Ho.obj (evenPicardSpectrum p))
    (hj : j = ClassicalMap) :
    j = (kuRankLocalVirtualIso p).hom ≫ classicalJVirtualSpectrum p q hpq := by
  unfold classicalJVirtualSpectrum
  rw [hj, Iso.hom_inv_id_assoc]
  exact classicalRowJ_eq_groupCompletion p q hpq

/-- The completed classifier on the literal integer-indexed localized BU space. -/
def classicalJVirtualBU :
    SSetW.weakEquivalences.{1}.Q.obj (intTimesLocalBU p) ⟶
      derivedZeroSpace.obj (Ho.obj (evenPicardSpectrum p)) :=
  (kuRankLocalVirtualZeroIso p).inv ≫ derivedZeroSpace.map (classicalJVirtualSpectrum p q hpq)

/-- The zero-space comparison for the whole integer-indexed localized BU source. -/
theorem classicalRowJ_zero_eq_virtualBU
    (j : Ho.obj (kuLocalRankPullback p : Spectrum.{1}) ⟶ Ho.obj (evenPicardSpectrum p))
    (hj : j = ClassicalMap) :
    derivedZeroSpace.map j = (kuZeroSpaceIso p).hom ≫ classicalJVirtualBU p q hpq := by
  rw [classicalRowJ_eq_virtualClassifier p q hpq j hj, Functor.map_comp]
  simp only [kuZeroSpaceIso, classicalJVirtualBU, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- The group-completed classical J on the two concrete spaces in Theorem 5.12. -/
def classicalJ :
    SSetW.weakEquivalences.{1}.Q.obj (intTimesLocalBU p) ⟶
      SSetW.weakEquivalences.{1}.Q.obj (StableAdams.EvenPicardSpectrum.evenPicardSpace p) :=
  classicalJVirtualBU p q hpq ≫ (evenPicardZeroSpaceIso p).hom

/-- The actual derived zero of the stable classical composite lifts the global classical map. -/
theorem classicalRowJ_zero_lifts_localBU
    (j : Ho.obj (kuLocalRankPullback p : Spectrum.{1}) ⟶ Ho.obj (evenPicardSpectrum p))
    (hj : j = ClassicalMap) :
    derivedZeroSpace.map j ≫ (evenPicardZeroSpaceIso p).hom =
      (kuZeroSpaceIso p).hom ≫ classicalJ p q hpq := by
  rw [classicalRowJ_zero_eq_virtualBU p q hpq j hj, Category.assoc]
  rfl

/-- The global classical map is independent of the auxiliary prime for the Adams operation. -/
theorem classicalJ_independent (r : ℕ) [Fact r.Prime] (hpr : p ≠ r) :
    classicalJ p q hpq = classicalJ p r hpr := rfl

end StableAdams.PLocalStableAdamsConjecture
