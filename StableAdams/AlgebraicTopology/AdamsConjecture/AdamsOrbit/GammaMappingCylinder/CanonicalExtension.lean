module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitJMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The canonical Γ-space factorization of Theorem 5.12

The actual orbit classifier is the Segal spectrum of the extension across the
corrected Γ-space interval pushout of Kitchloo, Section 5. Both the base
classifier and the entire interval map specify the extension.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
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
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR (fractureAdamsOperation_isEquiv p q hpq)
local notation "j" => rfZeroRigidBarMayClassifier Bpre X hR
local notation "hj" => original_rf_may_classifier_adams Bpre a X hR (fractureAdamsOperation_isEquiv p q hpq)

/-- After the actual orbit comparisons, the named stable factorization is the
spectrification of the manuscript's invariant extension followed by the May roof. -/
theorem homotopyOrbitJ_fromCorrectedGammaCylinder :
    (endomorphismDerivedIso m Ho).hom ≫ (jOrbitIsoConcrete p q hpq).inv ≫
      homotopyOrbitJ p q hpq =
    Ho.map (GammaSpace.nablaMap (gammaInvariantExtension m j hj)) ≫ mayToEvenPicardHo p := by
  let e := jOrbitIsoConcrete p q hpq
  let d := endomorphismDerivedIso m Ho
  let k := Ho.map (endomorphismDerivedInvariant m j hj)
  change d.hom ≫ e.inv ≫ (e.hom ≫ k) ≫ mayToEvenPicardHo p = _
  calc
    _ = d.hom ≫ ((e.inv ≫ e.hom ≫ k) ≫ mayToEvenPicardHo p) :=
      congrArg (d.hom ≫ ·) (Category.assoc _ _ _).symm
    _ = d.hom ≫ k ≫ mayToEvenPicardHo p :=
      congrArg (fun t => d.hom ≫ t ≫ mayToEvenPicardHo p) (Iso.inv_hom_id_assoc e k)
    _ = (d.hom ≫ k) ≫ mayToEvenPicardHo p := (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ mayToEvenPicardHo p) (endomorphismDerivedInvariant_compare m j hj Ho)

end StableAdams.PLocalStableAdamsConjecture
