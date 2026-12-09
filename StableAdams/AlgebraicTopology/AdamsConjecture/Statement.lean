module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitJMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.LocalizedBorelBundle
public import StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.SourceComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.CompactifiedGLIntegralRank
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.ClosingEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PrimeUnit
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.UnitVertexIsUnit
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FibrantReplacement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The statement of the `p`-local stable Adams conjecture

Kitchloo, Theorem 5.12. This file defines the stable map `stableJ` and states the theorem:
`StableAdamsConjectureFor p q hpq` for fixed primes `p ≠ q`, and `StableAdamsConjecture` for all of
them. `NamedObjectsFor p q` and `NamedObjects` state three properties of the objects named in the
theorem: the target of `stableJ` is the even Picard spectrum, the comparison `kuIsoCompactifiedBGL p`
of `ku_(p)` with the spectrum of `Bex` is compatible with the maps to `Hℤ`, and `ψ^q` acts on
`π_{2n}(ku_(p))` by `q^n`.

The statement has two models of `BGL^top_(p)(ℂ)`, as Theorem 5.10 of the paper does: the fracture
model `Bfrac`, on which `ψ^q` acts, and `Bex`, the `p`-localization of the `Γ`-space with rigid
sections `BGL^top(ℂ, S)` of Example 3.14.

* `stableJ p q hpq : ku_(p) ⟶ pic^ev S_(p)` in the stable homotopy category is
  `kuIsoCompactifiedBGL.hom ≫ stableMayClassifier Bex X _ ≫ mayToEvenPicardHo`: the comparison of
  `ku_(p)` with the spectrum of `Bex`, the classifier of `Bex`, and the comparison with the even
  Picard spectrum.
* `homotopyOrbitJ p q hpq : ku_{hψ^q} ⟶ pic^ev S_(p)` is
  `homotopyOrbitMayClassifier ≫ mayToEvenPicardHo`.
* `ψ^q` on `ku_(p)` and the map to its homotopy orbits are the endomorphism `fractureAdamsOperation`
  of the fracture model and its homotopy-coequalizer inclusion `homotopyOrbitInclusion`, both
  transported along `e ≪≫ (kuIsoCompactifiedBGL p).symm`. Here `e` is a composite of isomorphisms
  induced by equivalences of the two models (`IsZeroSectionZigzag`).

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

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "Bfrac" => arithmeticFractureBGL p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
  (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "Bex" => PLoc.componentwisePLocalization p StableAdams.ArithmeticFractureSquare.Coherent.compactifiedGLRigidSections
local notation "Xs" => singularLocalTwoSphere p
local notation "hRfrac" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hRex" => isSectioned_reedyFibrant_compactifiedGL p q hpq

/-! ## The named maps -/

/-- The stable map `J : ku_(p) ⟶ pic^ev S_(p)`: the comparison of `ku_(p)` with the spectrum of the
`p`-localization of `BGL^top(ℂ, S)` of Example 3.14, the classifier of that `p`-localization as a
sectioned fibration with fibres the smash powers of the `p`-local 2-sphere, and the comparison with the
even Picard spectrum. -/
def stableJ : Ho.obj (kuLocalRankPullback p : Spectrum.{1}) ⟶ Ho.obj (evenPicardSpectrum p) :=
  (kuIsoCompactifiedBGL p).hom ≫ stableMayClassifier Bex Xs hRex ≫ mayToEvenPicardHo p

/-- The classifier of the fracture model followed by the roof. -/
abbrev placJFrac : Ho.obj ((reedyZeroSection Bfrac).nabla : Spectrum.{1}) ⟶ Ho.obj (evenPicardSpectrum p) :=
  stableMayClassifier Bfrac Xs hRfrac ≫ mayToEvenPicardHo p

/- The source comparison `fractureToKuIso p q e` (through a zigzag `e`) is defined in
`AdamsConjecture/StableJHomomorphism/SourceComparison.lean`, below this file. -/

/-! ## The target -/

/-- **The `p`-local stable Adams conjecture** (Kitchloo, Theorem 5.12) for primes `p ≠ q`. A zigzag
comparison `e` of the fracture model with the `p`-localization of `BGL^top(ℂ, S)` of Example 3.14
exists (Theorem 5.10), and
1. `stableJ` lifts the classical `J`, rank by rank as in the proof of the theorem in the paper: in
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
  (∃ e : Ho.obj ((reedyZeroSection Bfrac).nabla : Spectrum.{1}) ≅ Ho.obj ((reedyZeroSection Bex).nabla : Spectrum.{1}),
      IsZeroSectionZigzag Bfrac Bex e) ∧
    ((∀ grade : Vec 1,
        rankBaseToKuZeroSpace p grade ≫ derivedZeroSpace.map (stableJ p q hpq) =
          (rankBarBaseIso p q hpq grade).inv ≫ rankClassifierToPicard p grade) ∧
      UnaryJClassifiesBorelBundle p) ∧
    (∀ e : Ho.obj ((reedyZeroSection Bfrac).nabla : Spectrum.{1}) ≅ Ho.obj ((reedyZeroSection Bex).nabla : Spectrum.{1}),
      IsZeroSectionZigzag Bfrac Bex e →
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

/-- Three properties of the objects named in `StableAdamsConjectureFor`, for primes `p ≠ q`:
1. (Kitchloo, proof of Theorem 5.12) the map `rectifiedMayToEvenPicard p`, from the spectrum of the
   rectified May `Γ`-space of the `p`-local 2-sphere to `evenPicardSpectrum p`, is a stable weak
   equivalence, so the target of `stableJ` is the even Picard spectrum;
2. (Kitchloo, Section 1, Example 3.13 and proof of Theorem 5.12) the source comparison
   `kuIsoCompactifiedBGL p` is an identification over `Hℤ`: it carries the integral rank map
   `reedyZeroSectionIntegralRank` of the spectrum of `Bex` to the map `kuUnderlineToHZ p` of
   `ku_(p)` to `Hℤ`;
3. (Kitchloo, Remark 24) for every zigzag comparison `e`, `ψ^q` acts on `π_{2n}(ku_(p))` by `q^n` for
   every `n ≥ 0`. -/
def NamedObjectsFor : Prop :=
  Spectrum.IsStableWeakEquivalence (StableAdams.EvenPicardSpectrum.MayRectification.rectifiedMayToEvenPicard p) ∧
  (kuIsoCompactifiedBGL p).hom ≫ reedyZeroSectionIntegralRank Bex = kuUnderlineToHZ p ∧
    ∀ e : Ho.obj ((reedyZeroSection Bfrac).nabla : Spectrum.{1}) ≅ Ho.obj ((reedyZeroSection Bex).nabla : Spectrum.{1}),
      IsZeroSectionZigzag Bfrac Bex e →
        ∀ n : ℕ, ∀ x : (kuLocalRankPullback p : Spectrum.{1}).stableHomotopyGroup (2 * (n : ℤ)),
          stableHomotopyGroupHoMap (2 * (n : ℤ)) (hoConjugate (fractureAdamsOperation p q) (fractureToKuIso p q e)) x = q ^ n • x

/-- `NamedObjectsFor` for all primes `p ≠ q`. -/
def NamedObjects : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ q → NamedObjectsFor p q

/-! ## The source comparison and `stableJ` -/

/-- Along any zigzag, the source comparison carries the fracture classifier to `stableJ`. -/
theorem fractureToKuIso_hom_stableJ {e} (he : IsZeroSectionZigzag Bfrac Bex e) :
    (fractureToKuIso p q e).hom ≫ stableJ p q hpq = placJFrac p q hpq := by
  change (e.hom ≫ (kuIsoCompactifiedBGL p).inv) ≫ (kuIsoCompactifiedBGL p).hom ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
    stableMayClassifier_zigzag_all he Xs hRfrac hRex]

end StableAdams.PLocalStableAdamsConjecture
