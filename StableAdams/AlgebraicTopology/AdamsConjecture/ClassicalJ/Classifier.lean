module

public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.ZigzagInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.LocalizedBGL
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.WeakEquivalence
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The classifier of the fracture pullback and of the `p`-localized topological row

Kitchloo, proof of Theorem 5.12.

Let `Bfrac` be the fracture pullback
`AFS.afsObj (kapAn p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))`
and `Bcl` the `p`-localized topological `GL` row
`PLoc.componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet)) analyticBaseVertex)`.

`classicalRow_classifier`: if the Reedy replacement of `Bfrac` is sectioned over
`singularLocalTwoSphere p`, the marked ladder `weaklyEquivalent_afsKapAn_plTop_marked` gives an
isomorphism `e` between the zero-section spectra of `Bfrac` and `Bcl` in the stable homotopy
category which is an `IsZeroSectionZigzag` and satisfies
`e.hom ≫ stableMayClassifier Bcl = stableMayClassifier Bfrac`. The sectioned structure of the
replacement of `Bcl` is `isSectioned_reedyFibrant_localizedBGL`.

Not asserted: that the classifier of the localized row is the localization of the
one-point-compactification map of the unlocalized row
`glDiskRigidSections (singularAnalyticRealization (𝟭 SSet)) analyticBaseVertex`.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory MonoidalCategory
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationInvariance
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace StableAdams.PLocalStableAdamsConjecture

variable (p : ℕ) [Fact p.Prime] (q : ℕ) [Fact q.Prime] (hpq : p ≠ q)

local notation "Bfrac" => StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.afsObj
  (StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.kapAn p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
    (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))
local notation "Bcl" => StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc.componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) analyticBaseVertex)
local notation "X" => singularLocalTwoSphere p

/-- The marked ladder carries the classifier of the fracture pullback to the classifier of the
`p`-localized topological row. -/
theorem classicalRow_classifier (hR : IsSectioned X (RF.obj Bfrac)) :
    ∃ e : Ho.obj ((reedyZeroSection Bfrac).nabla : Spectrum.{1}) ≅
        Ho.obj ((reedyZeroSection Bcl).nabla : Spectrum.{1}),
      IsZeroSectionZigzag Bfrac Bcl e ∧
        e.hom ≫ stableMayClassifier Bcl X (isSectioned_reedyFibrant_localizedBGL p q hpq hR) =
          stableMayClassifier Bfrac X hR :=
  stableMayClassifier_zigzag (weaklyEquivalent_afsKapAn_plTop_marked p q hpq) X hR
    (isSectioned_reedyFibrant_localizedBGL p q hpq hR)

end StableAdams.PLocalStableAdamsConjecture
