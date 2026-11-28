module

public import StableAdams.Main

/-!
# The `p`-local stable Adams conjecture: proof

The statement is the one in `Challenge/StableAdamsChallenge.lean`, where it is explained. The proof is
`StableAdams.stableAdamsConjecture`.
-/

public section

open CategoryTheory
open StableAdams.PLocalStableAdamsConjecture
open StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

/-- The fracture model of `BGL^top_(p)(ℂ)`, a `Γ`-space with rigid sections. -/
local notation "fractureBGL" =>
  arithmeticFractureBGL p (ArithmeticFractureSquare.wittComplexEmbedding q)
    (ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus.completedPointBaseVertex p)
    (ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus.pairingBaseVertex p)
    (ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus.etaleBaseVertex p)
    (ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus.etaleBaseVertex p)
    (ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus.etaleBaseVertex p)

/-- The topological model of `BGL^top_(p)(ℂ)`: the `GL` row of analytic spaces, `p`-localized componentwise. -/
local notation "localizedBGL" =>
  ArithmeticFractureSquare.RigidReedyU.PLoc.componentwisePLocalization p
    (ArithmeticFractureSquare.ModP.Et.glDiskRigidSections
      (EtaleHomotopyType.RigidNerveEtaleComparison.singularAnalyticRealization (𝟭 SSet))
      ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus.analyticBaseVertex)

set_option quotPrecheck false in
/-- The spectrum of the fracture model, in the stable homotopy category. -/
local notation "fractureKU" => Ho.obj (GammaSpace.nabla (reedyZeroSection fractureBGL) : Spectrum.{1})

set_option quotPrecheck false in
/-- The spectrum of the topological model, in the stable homotopy category. -/
local notation "localizedKU" => Ho.obj (GammaSpace.nabla (reedyZeroSection localizedBGL) : Spectrum.{1})

/-- `ψ^q` on `ku_(p)`, read through a comparison `e` of the two models. -/
local notation "ψ[" e "]" => hoConjugate (fractureAdamsOperation p q) (fractureToKuIso p q e)

/-- **Theorem PLAC** (Kitchloo, Theorem 5.12): the `p`-local stable Adams conjecture. -/
theorem main :
    -- A comparison of the fracture model with the topological model exists.
    (∃ e : fractureKU ≅ localizedKU, IsZeroSectionZigzag fractureBGL localizedBGL e) ∧
    -- 1, 2. For every such comparison, `J` is invariant under `ψ^q`, and `J` is the restriction of
    -- `J_q` along the map from `ku_(p)` to the homotopy orbits of `ψ^q`.
    (∀ e : fractureKU ≅ localizedKU, IsZeroSectionZigzag fractureBGL localizedBGL e →
      ψ[e] ≫ stableJ p q hpq = stableJ p q hpq ∧
      homotopyOrbitInclusionOfIso (fractureAdamsOperation p q) (fractureToKuIso p q e) ≫
        homotopyOrbitJ p q hpq = stableJ p q hpq) ∧
    -- 3. `π₁(ku_{hψ^q}) ≅ ℤ`, by an isomorphism sending the class `homotopyOrbitPiOneGenerator` to `1`.
    (∃ φ : (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1}).stableHomotopyGroup 1 ≃+ ℤ,
      φ (homotopyOrbitPiOneGenerator p q hpq) = 1) ∧
    -- 4. `J_q` sends that generator to `q ∈ ℤ_(p)^× = π₁(pic^ev S_(p))`.
    picardPiOneUnitCoordinate (unit_mayUnitVertex p)
      (Spectrum.stableHomotopyGroupMap (evenPicardToPicard p) 1
        (stableHomotopyGroupHoMap 1 (homotopyOrbitJ p q hpq) (homotopyOrbitPiOneGenerator p q hpq))) =
      primeLocalUnit p q hpq ∧
    -- 5. In each rank, the classifier underlying `J` classifies the localized Borel sphere bundle.
    UnaryJIsBorelClassifier p ∧
    -- 6. The map `rectifiedMayToEvenPicard`, through which `J` reaches `pic^ev S_(p)`, is a stable
    -- weak equivalence.
    Spectrum.IsStableWeakEquivalence (EvenPicardSpectrum.MayRectification.rectifiedMayToEvenPicard p) ∧
    -- 7. In each rank `n`, the zero space of `J` restricts to the unstable `J` of that rank.
    (∀ grade : ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec 1,
      frameBarToKuZeroSpace p q hpq grade ≫ derivedZeroSpace.map (stableJ p q hpq) =
        gradewiseUnstableJ p grade) ∧
    -- 8. `ψ^q` acts on `π_{2n}(ku_(p))` by `q^n`, for every `n ≥ 0`.
    ∀ e : fractureKU ≅ localizedKU, IsZeroSectionZigzag fractureBGL localizedBGL e →
      ∀ n : ℕ, ∀ x : (kuLocalRankPullback p : Spectrum.{1}).stableHomotopyGroup (2 * (n : ℤ)),
        stableHomotopyGroupHoMap (2 * (n : ℤ)) ψ[e] x = q ^ n • x
 :=
  stableAdamsConjecture p q hpq

end StableAdams
