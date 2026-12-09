module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.FractureBarOrbitComparison
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.DerivedInvariantMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.AdamsInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.Zigzag.RectifiedTotal
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.FractureModel
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "a" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "C" => StableAdams.EvenPicardSpectrum.mayZeroSectionGamma X
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR hA
local notation "j" => rfZeroRigidBarMayClassifier Bpre X hR
local notation "hj" => original_rf_may_classifier_adams Bpre a X hR hA

/-- The marked orbit classifier into the fixed left endpoint of the original May roof. -/
def homotopyOrbitMayClassifier :
    Ho.obj (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1}) ⟶ Ho.obj ((C).nabla : Spectrum.{1}) :=
  (jOrbitIsoConcrete p q hpq).hom ≫ Ho.map (endomorphismDerivedInvariant m j hj)

/-- On the corrected-bar inclusion the map has precisely the original classifier as base leg. -/
theorem homotopyOrbitMayClassifier_bar_base :
    homotopyOrbitInclusion (GammaSpace.nablaMap m) ≫
        ((jOrbitIsoConcrete p q hpq).inv ≫ homotopyOrbitMayClassifier p q hpq) =
      Ho.map (GammaSpace.nablaMap j) := by
  let S : Spectrum.{1} := (rfZeroRigidBarGamma Bpre X hR).nabla
  let f : S ⟶ S := GammaSpace.nablaMap m
  let jf : S ⟶ ((C).nabla : Spectrum.{1}) := GammaSpace.nablaMap j
  let hf : f ≫ jf = jf := nabla_invariant m j hj
  let b := StableAdams.FreeSequentialSpectra.base (𝟙 S) f
  let d := StableAdams.SequentialDerivedCoequalizer.derivedIso (adamsPair f) Ho
  let k := endomorphismDerivedInvariant m j hj
  let s := StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus.spectrumInvariantExtension f jf hf
  let e := jOrbitIsoConcrete p q hpq
  have hIncl : homotopyOrbitInclusion f = Ho.map b ≫ d.hom := rfl
  have hInv : e.inv ≫ homotopyOrbitMayClassifier p q hpq = Ho.map k := by
    change e.inv ≫ (e.hom ≫ Ho.map k) = Ho.map k
    exact Iso.inv_hom_id_assoc e _
  have hDerived : d.hom ≫ Ho.map k = Ho.map s :=
    endomorphismDerivedInvariant_spectral m j hj Ho
  have hBase : b ≫ s = jf :=
    StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus.spectrumInvariantExtension_base f jf hf
  calc
    _ = homotopyOrbitInclusion f ≫ Ho.map k := congrArg (homotopyOrbitInclusion f ≫ ·) hInv
    _ = (Ho.map b ≫ d.hom) ≫ Ho.map k := congrArg (· ≫ Ho.map k) hIncl
    _ = Ho.map b ≫ (d.hom ≫ Ho.map k) := Category.assoc _ _ _
    _ = Ho.map b ≫ Ho.map s := congrArg (Ho.map b ≫ ·) hDerived
    _ = Ho.map (b ≫ s) := (Ho.map_comp b s).symm
    _ = _ := congrArg Ho.map hBase

end StableAdams.PLocalStableAdamsConjecture
