module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitJMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.LocalizedBorelBundle
public import StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.SourceComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.ClosingEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PrimeUnit
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.UnitVertexIsUnit
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FibrantReplacement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The statement of the `p`-local stable Adams conjecture

Kitchloo, Theorem 5.12. This file defines the stable map `stableJ`, proves that the classifier is
natural along zigzags of comparisons, and states the theorem: `StableAdamsConjectureFor p q hpq` for
fixed primes `p ≠ q`, and `StableAdamsConjecture` for all of them. `NamedObjectsFor p q` and
`NamedObjects` state two properties of the objects named in the theorem: the target of `stableJ` is
the even Picard spectrum, and `ψ^q` acts on `π_{2n}(ku_(p))` by `q^n`.

The statement uses named maps.

* `stableJ p q hpq : ku_(p) ⟶ pic^ev S_(p)` in the stable homotopy category is
  `kuIsoLocalizedBGL.hom ≫ stableMayClassifier Bcl X _ ≫ mayToEvenPicardHo`: the comparison of
  `ku_(p)` with the spectrum of the `p`-localized topological model, the classifier of that model, and
  the comparison with the even Picard spectrum.
* `homotopyOrbitJ p q hpq : ku_{hψ^q} ⟶ pic^ev S_(p)` is
  `homotopyOrbitMayClassifier ≫ mayToEvenPicardHo`.
* `ψ^q` on `ku_(p)` and the map to its homotopy orbits are the endomorphism `fractureAdamsOperation`
  of the fracture model and its homotopy-coequalizer inclusion `homotopyOrbitInclusion`, both
  transported along `e ≪≫ (kuIsoLocalizedBGL p).symm`. Here `e` is a composite of isomorphisms induced
  by equivalences of the two models (`IsZeroSectionZigzag`).

The statement asserts its clauses for every such `e`, so no clause depends on a choice of comparison.
Because the classifier is natural along every zigzag (`stableMayClassifier_zigzag_all`), the map `J`
is the single map `stableJ` for every `e`.

`Challenge/StableAdamsChallenge.lean` states the theorem in unfolded form and lists every constant that
occurs in it.
-/

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.SectionedFibrationClassification StableAdams.PicardFundamentalGroup StableAdams.PicardGammaSpace StableAdams.MappingTorusLoopClass
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
open StableAdams.SequentialDerivedCoequalizer
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.EtaleHomotopyType.Straighten StableAdams.EtaleHomotopyType StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationInvariance

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

/-! ## Naturality of the classifier along every zigzag -/

/-- Every zigzag of zero-section isomorphisms transports sectioning. -/
theorem IsZeroSectionZigzag.isSectioned_iff {A B : RigSObj.{1}} {e} (h : IsZeroSectionZigzag A B e)
    (X : SmashPow.PtSSet.{1}) : IsSectioned X (RF.obj A) ↔ IsSectioned X (RF.obj B) := by
  induction h with
  | rel g hg => exact replaced_isSectioned_iff g hg X
  | refl A => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jk => exact ih.trans jk

/-- The classifier on literal zero-section spectra is natural along **every** zigzag, not only
along one chosen composite. -/
theorem stableMayClassifier_zigzag_all {A B : RigSObj.{1}} {e} (h : IsZeroSectionZigzag A B e)
    (X : SmashPow.PtSSet.{1}) :
    ∀ (hA : IsSectioned X (RF.obj A)) (hB : IsSectioned X (RF.obj B)),
      e.hom ≫ stableMayClassifier B X hB = stableMayClassifier A X hA := by
  induction h with
  | rel g hg =>
    intro hA hB
    exact stableMayClassifier_natural g X hA hB (isEquiv_RF_map hg)
  | refl A =>
    intro hA hB
    exact Category.id_comp _
  | symm _ ih =>
    intro hA hB
    rw [← ih hB hA, Iso.symm_hom, Iso.inv_hom_id_assoc]
  | trans hab _ ih jk =>
    intro hA hC
    have hB := (hab.isSectioned_iff X).1 hA
    change (_ ≫ _) ≫ _ = _
    rw [Category.assoc, jk hB hC, ih hA hB]

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "Bfrac" => arithmeticFractureBGL p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
  (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "Bcl" => PLoc.componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet)) analyticBaseVertex)
local notation "Bex" => PLoc.componentwisePLocalization p StableAdams.ArithmeticFractureSquare.Coherent.compactifiedGLRigidSections
local notation "Xs" => singularLocalTwoSphere p
local notation "hRfrac" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hRcl" => isSectioned_reedyFibrant_localizedBGL p q hpq (isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq)

/-! ## The named maps -/

/-- The stable map `J : ku_(p) ⟶ pic^ev S_(p)`: the comparison of `ku_(p)` with the localized
topological model, the classifier of that model, and the comparison with the even Picard spectrum. -/
def stableJ : Ho.obj (kuLocalRankPullback p : Spectrum.{1}) ⟶ Ho.obj (evenPicardSpectrum p) :=
  (kuIsoLocalizedBGL p).hom ≫ stableMayClassifier Bcl Xs hRcl ≫ mayToEvenPicardHo p

include hpq in
/-- **Theorem 5.10, second property**, for the `p`-localization of `BGL^top(ℂ, S)` of Example 3.14:
its Reedy replacement is a sectioned fibration with fibres the smash powers of the `p`-local
2-sphere. -/
theorem isSectioned_reedyFibrant_compactifiedGL : IsSectioned Xs (RF.obj Bex) :=
  (replaced_isSectioned_zigzag
    (StableAdams.ArithmeticFractureSquare.Coherent.localizedTopRow_weaklyEquivalent_compactifiedGL p analyticBaseVertex) Xs).1 hRcl

/-- The classical stable `J`: the classifier of the `p`-localization of the compactified universal
bundles `BGL^top(ℂ, S) → BGL^top(ℂ)` of Example 3.14, as a sectioned fibration with fibres the smash
powers of the `p`-local 2-sphere, followed by the comparison with the even Picard spectrum. -/
def compactifiedGLJ : Ho.obj ((reedyZeroSection Bex).nabla : Spectrum.{1}) ⟶ Ho.obj (evenPicardSpectrum p) :=
  stableMayClassifier Bex Xs (isSectioned_reedyFibrant_compactifiedGL p q hpq) ≫ mayToEvenPicardHo p

include hpq in
/-- A zigzag comparison of the topological model with the `p`-localization of Example 3.14 exists. -/
theorem exists_compactifiedGL_zigzag :
    ∃ e : Ho.obj ((reedyZeroSection Bcl).nabla : Spectrum.{1}) ≅ Ho.obj ((reedyZeroSection Bex).nabla : Spectrum.{1}),
      IsZeroSectionZigzag Bcl Bex e := by
  obtain ⟨e, he, -⟩ := stableMayClassifier_zigzag
    (StableAdams.ArithmeticFractureSquare.Coherent.localizedTopRow_weaklyEquivalent_compactifiedGL p analyticBaseVertex)
    Xs hRcl (isSectioned_reedyFibrant_compactifiedGL p q hpq)
  exact ⟨e, he⟩

/-- Along any zigzag, `stableJ` is the classical stable `J` of Example 3.14. -/
theorem stableJ_eq_compactifiedGLJ {e} (he : IsZeroSectionZigzag Bcl Bex e) :
    (kuIsoLocalizedBGL p).hom ≫ e.hom ≫ compactifiedGLJ p q hpq = stableJ p q hpq := by
  unfold compactifiedGLJ stableJ
  rw [← Category.assoc e.hom,
    stableMayClassifier_zigzag_all he Xs hRcl (isSectioned_reedyFibrant_compactifiedGL p q hpq)]

/-- The classifier of the fracture model followed by the roof. -/
abbrev placJFrac : Ho.obj ((reedyZeroSection Bfrac).nabla : Spectrum.{1}) ⟶ Ho.obj (evenPicardSpectrum p) :=
  stableMayClassifier Bfrac Xs hRfrac ≫ mayToEvenPicardHo p

/- The source comparison `fractureToKuIso p q e` (through a zigzag `e`) is defined in
`AdamsConjecture/StableJHomomorphism/SourceComparison.lean`, below this file. -/

/-! ## The target -/

/-- **The `p`-local stable Adams conjecture** (Kitchloo, Theorem 5.12) for primes `p ≠ q`. A zigzag
comparison `e` of the fracture model with the `p`-localized topological model exists, and
1. `stableJ` lifts the classical `J`. A zigzag comparison of the topological model with the
   `p`-localization of `BGL^top(ℂ, S)` of Example 3.14 exists (Theorem 5.10), and along every such
   comparison `stableJ` is `compactifiedGLJ`, the classifier of that `p`-localization. Rank by rank,
   as in the proof of the theorem in the paper: in
   every rank, the derived zero space of `stableJ` restricts along `rankBaseToKuZeroSpace`, the standard
   map of the rank-`n` base to `Ω^∞ ku_(p)`, to the classifying map of the bar model of the rank-`n`
   fibration (`rankBarBaseIso`, `rankClassifierToPicard`), and that classifying map classifies the
   localized compactified Borel bundle, section included (`UnaryJClassifiesBorelBundle`);
2. for every such `e`, `stableJ` is invariant under `ψ^q`, read through `e`, and `homotopyOrbitJ`
   restricts to `stableJ` along the map to the homotopy orbits of `ψ^q`;
3. `π₁(ku_{hψ^q}) ≅ ℤ` by an isomorphism sending the class `homotopyOrbitPiOneGenerator` to `1`, so
   that class is a generator;
4. `homotopyOrbitJ` sends that class to `q ∈ ℤ_(p)^× = π₁(pic^ev S_(p))`. -/
def StableAdamsConjectureFor : Prop :=
  (∃ e : Ho.obj ((reedyZeroSection Bfrac).nabla : Spectrum.{1}) ≅ Ho.obj ((reedyZeroSection Bcl).nabla : Spectrum.{1}),
      IsZeroSectionZigzag Bfrac Bcl e) ∧
    ((∃ e : Ho.obj ((reedyZeroSection Bcl).nabla : Spectrum.{1}) ≅ Ho.obj ((reedyZeroSection Bex).nabla : Spectrum.{1}),
        IsZeroSectionZigzag Bcl Bex e) ∧
      (∀ e : Ho.obj ((reedyZeroSection Bcl).nabla : Spectrum.{1}) ≅ Ho.obj ((reedyZeroSection Bex).nabla : Spectrum.{1}),
        IsZeroSectionZigzag Bcl Bex e →
          (kuIsoLocalizedBGL p).hom ≫ e.hom ≫ compactifiedGLJ p q hpq = stableJ p q hpq) ∧
      (∀ grade : Vec 1,
        rankBaseToKuZeroSpace p grade ≫ derivedZeroSpace.map (stableJ p q hpq) =
          (rankBarBaseIso p q hpq grade).inv ≫ rankClassifierToPicard p grade) ∧
      UnaryJClassifiesBorelBundle p) ∧
    (∀ e : Ho.obj ((reedyZeroSection Bfrac).nabla : Spectrum.{1}) ≅ Ho.obj ((reedyZeroSection Bcl).nabla : Spectrum.{1}),
      IsZeroSectionZigzag Bfrac Bcl e →
        hoConjugate (fractureAdamsOperation p q) (fractureToKuIso p q e) ≫ stableJ p q hpq = stableJ p q hpq ∧
        homotopyOrbitInclusionOfIso (fractureAdamsOperation p q) (fractureToKuIso p q e) ≫ homotopyOrbitJ p q hpq =
          stableJ p q hpq) ∧
    (∃ φ : (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1}).stableHomotopyGroup 1 ≃+ ℤ,
      φ (homotopyOrbitPiOneGenerator p q hpq) = 1) ∧
    picardPiOneUnitCoordinate (unit_mayUnitVertex p) (stableHomotopyGroupMap (evenPicardToPicard p) 1
      (stableHomotopyGroupHoMap 1 (homotopyOrbitJ p q hpq) (homotopyOrbitPiOneGenerator p q hpq))) =
        primeLocalUnit p q hpq

/-- The final statement for all primes `p ≠ q`. -/
def StableAdamsConjecture : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q), StableAdamsConjectureFor p q hpq

/-- Two properties of the objects named in `StableAdamsConjectureFor`, for primes `p ≠ q`:
1. (Kitchloo, proof of Theorem 5.12) the map `rectifiedMayToEvenPicard p`, from the spectrum of the
   May `Γ`-space of the `p`-local 2-sphere to `evenPicardSpectrum p`, is a stable weak equivalence, so
   the target of `stableJ` is the even Picard spectrum;
2. (Kitchloo, Remark 24) for every zigzag comparison `e`, `ψ^q` acts on `π_{2n}(ku_(p))` by `q^n` for
   every `n ≥ 0`. -/
def NamedObjectsFor : Prop :=
  Spectrum.IsStableWeakEquivalence (StableAdams.EvenPicardSpectrum.MayRectification.rectifiedMayToEvenPicard p) ∧
    ∀ e : Ho.obj ((reedyZeroSection Bfrac).nabla : Spectrum.{1}) ≅ Ho.obj ((reedyZeroSection Bcl).nabla : Spectrum.{1}),
      IsZeroSectionZigzag Bfrac Bcl e →
        ∀ n : ℕ, ∀ x : (kuLocalRankPullback p : Spectrum.{1}).stableHomotopyGroup (2 * (n : ℤ)),
          stableHomotopyGroupHoMap (2 * (n : ℤ)) (hoConjugate (fractureAdamsOperation p q) (fractureToKuIso p q e)) x = q ^ n • x

/-- `NamedObjectsFor` for all primes `p ≠ q`. -/
def NamedObjects : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ q → NamedObjectsFor p q

/-! ## The source comparison and `stableJ` -/

/-- Along any zigzag, the source comparison carries the fracture classifier to `stableJ`. -/
theorem fractureToKuIso_hom_stableJ {e} (he : IsZeroSectionZigzag Bfrac Bcl e) :
    (fractureToKuIso p q e).hom ≫ stableJ p q hpq = placJFrac p q hpq := by
  change (e.hom ≫ (kuIsoLocalizedBGL p).inv) ≫ (kuIsoLocalizedBGL p).hom ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
    stableMayClassifier_zigzag_all he Xs hRfrac hRcl]

end StableAdams.PLocalStableAdamsConjecture
