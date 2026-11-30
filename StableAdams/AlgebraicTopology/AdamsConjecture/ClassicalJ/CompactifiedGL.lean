module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.Classifier
public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.SourceComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.LocalizedZigzagSpan
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ReedyReplacement
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `p`-localization of Example 3.14 as the topological model

Kitchloo, Example 3.14 and Theorem 5.10.

Let `Bex` be `componentwisePLocalization p compactifiedGLRigidSections`, the `p`-localization on every
rigid section of the `Γ`-space with rigid sections `BGL^top(ℂ, S)` of Example 3.14. This file relates
it to the fracture pullback `Bfrac` and to `ku_(p)`.

* `rowToCompactifiedIso p`: the isomorphism of zero-section spectra induced by the two legs
  `ztWeakRowLeg`, `ztWeakSphereLeg` of the span between the `p`-localized analytic `(𝒟, GL)` row and
  `Bex`; it is a zigzag of equivalences (`rowToCompactifiedIso_zigzag`).
* `kuIsoCompactifiedBGL p`: the comparison of `kuLocalRankPullback p` with the spectrum of `Bex`.
* `isSectioned_reedyFibrant_compactifiedGL`: the Reedy replacement of `Bex` is a sectioned fibration
  with fibres the smash powers of the `p`-local 2-sphere (Theorem 5.10, second property).
* `compactifiedGL_classifier`: a zigzag comparison of `Bfrac` with `Bex` exists, and it carries the
  classifier of `Bex` to the classifier of `Bfrac` (Theorem 5.10, first property, and naturality of
  the classifier).
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory MonoidalCategory
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.Coherent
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
local notation "Bcl" => componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) analyticBaseVertex)
local notation "Bex" => componentwisePLocalization p compactifiedGLRigidSections
local notation "X" => singularLocalTwoSphere p

/-- The isomorphism of zero-section spectra between the `p`-localized analytic `(𝒟, GL)` row and the
`p`-localization of Example 3.14, induced by the two legs of the span between them. -/
def rowToCompactifiedIso :
    Ho.obj ((reedyZeroSection Bcl).nabla : Spectrum.{1}) ≅ Ho.obj ((reedyZeroSection Bex).nabla : Spectrum.{1}) :=
  (rfZeroMapIso (plObjMapExact p (ztWeakRowLeg analyticBaseVertex))
      (isEquiv_RF_map (plObjMapExact_isEquiv p _ (ztWeakRowLeg_isEquiv analyticBaseVertex)))).symm ≪≫
    rfZeroMapIso (plObjMapExact p ztWeakSphereLeg)
      (isEquiv_RF_map (plObjMapExact_isEquiv p _ ztWeakSphereLeg_isEquiv))

theorem rowToCompactifiedIso_zigzag : IsZeroSectionZigzag Bcl Bex (rowToCompactifiedIso p) :=
  (IsZeroSectionZigzag.rel _ (plObjMapExact_isEquiv p _ (ztWeakRowLeg_isEquiv analyticBaseVertex))).symm.trans
    (IsZeroSectionZigzag.rel _ (plObjMapExact_isEquiv p _ ztWeakSphereLeg_isEquiv))

/-- The source comparison: `ku_(p)` is the spectrum of the `p`-localization of Example 3.14. It is
the comparison `kuIsoLocalizedBGL p` with the analytic row followed by `rowToCompactifiedIso p`. -/
def kuIsoCompactifiedBGL :
    Ho.obj (kuLocalRankPullback p : Spectrum.{1}) ≅ Ho.obj ((reedyZeroSection Bex).nabla : Spectrum.{1}) :=
  kuIsoLocalizedBGL p ≪≫ rowToCompactifiedIso p

include hpq in
/-- **Theorem 5.10, second property**: the Reedy replacement of the `p`-localization of Example 3.14
is a sectioned fibration with fibres the smash powers of the `p`-local 2-sphere. -/
theorem isSectioned_reedyFibrant_compactifiedGL : IsSectioned X (RF.obj Bex) :=
  (replaced_isSectioned_zigzag (localizedTopRow_weaklyEquivalent_compactifiedGL p analyticBaseVertex) X).1
    (isSectioned_reedyFibrant_localizedBGL p q hpq (isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq))

/-- **Theorem 5.10, first property**, with naturality of the classifier: a zigzag comparison of the
fracture pullback with the `p`-localization of Example 3.14 exists, and it carries the classifier of
the latter to the classifier of the former. -/
theorem compactifiedGL_classifier (hR : IsSectioned X (RF.obj Bfrac)) :
    ∃ e : Ho.obj ((reedyZeroSection Bfrac).nabla : Spectrum.{1}) ≅
        Ho.obj ((reedyZeroSection Bex).nabla : Spectrum.{1}),
      IsZeroSectionZigzag Bfrac Bex e ∧
        e.hom ≫ stableMayClassifier Bex X (isSectioned_reedyFibrant_compactifiedGL p q hpq) =
          stableMayClassifier Bfrac X hR := by
  obtain ⟨e, he, -⟩ := classicalRow_classifier p q hpq hR
  have h := he.trans (rowToCompactifiedIso_zigzag p)
  exact ⟨e ≪≫ rowToCompactifiedIso p, h,
    stableMayClassifier_zigzag_all h X hR (isSectioned_reedyFibrant_compactifiedGL p q hpq)⟩

end StableAdams.PLocalStableAdamsConjecture
