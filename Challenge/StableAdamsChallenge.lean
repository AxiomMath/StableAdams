module

public import StableAdams.AlgebraicTopology.AdamsConjecture.Statement

/-!
# The `p`-local stable Adams conjecture: statement

**Theorem 5.12** (Kitchloo, *The `p`-local stable Adams conjecture*). Let `p ≠ q` be primes. The
classical `p`-local `J`-homomorphism `J : ℤ × BU_(p) → Pic^ev S_(p) = Ω^∞ pic^ev S_(p)` lifts to a
stable map `J : ku_(p) → pic^ev S_(p)` that is invariant under precomposition with the Adams operation
`ψ^q`. More precisely, `J` admits a canonical factorization through a map
`J_q : ku_{hψ^q} → pic^ev S_(p)`, where `ku_{hψ^q}` is the homotopy coequalizer (homotopy orbits) of
the `ψ^q`-action on `ku_(p)`. Furthermore, `J_q` sends a generator of `π₁(ku_{hψ^q}) = ℤ` to
`q ∈ ℤ_(p)^× = π₁(pic^ev S_(p))`.

`StableAdams.main` states this theorem, with one clause for each part of it. `StableAdams.namedObjects`
states two facts that calibrate the target of `J` and the operation `ψ^q` against those of the paper.
`Solution/StableAdamsSolution.lean` proves both.

The spectra and maps in the statement are constructed in this library, not in Mathlib. The end of this
file lists them and says what the statement does and does not assert.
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

/-- The `p`-localization of the `Γ`-space with rigid sections `BGL^top(ℂ, S)` of Example 3.14. -/
local notation "compactifiedBGL" =>
  ArithmeticFractureSquare.RigidReedyU.PLoc.componentwisePLocalization p
    ArithmeticFractureSquare.Coherent.compactifiedGLRigidSections

set_option quotPrecheck false in
/-- The spectrum of the fracture model, in the stable homotopy category. -/
local notation "fractureKU" => Ho.obj (GammaSpace.nabla (reedyZeroSection fractureBGL) : Spectrum.{1})

set_option quotPrecheck false in
/-- The spectrum of the topological model, in the stable homotopy category. -/
local notation "localizedKU" => Ho.obj (GammaSpace.nabla (reedyZeroSection localizedBGL) : Spectrum.{1})

set_option quotPrecheck false in
/-- The spectrum of the `p`-localization of Example 3.14, in the stable homotopy category. -/
local notation "compactifiedKU" => Ho.obj (GammaSpace.nabla (reedyZeroSection compactifiedBGL) : Spectrum.{1})

/-- `ψ^q` on `ku_(p)`, read through a comparison `e` of the two models. -/
local notation "ψ[" e "]" => hoConjugate (fractureAdamsOperation p q) (fractureToKuIso p q e)

/-- **Theorem 5.12** (Kitchloo, *The `p`-local stable Adams conjecture*), for primes `p ≠ q`. -/
theorem main :
    -- Setup. `ψ^q` is defined on one model of `ku_(p)`, the fracture model, and `J` on another, the
    -- topological model. A comparison of the two models exists, and the clauses below that involve
    -- `ψ^q` hold for every such comparison.
    (∃ e : fractureKU ≅ localizedKU, IsZeroSectionZigzag fractureBGL localizedBGL e) ∧
    -- 1. `J` lifts the classical `J : ℤ × BU_(p) → Pic^ev S_(p)`.
    -- (a) The topological model is, as a `Γ`-space with rigid sections, the `p`-localization of
    --     `BGL^top(ℂ, S)` of Example 3.14 (Theorem 5.10), and under every such comparison `J` is the
    --     classifier of that `p`-localization.
    -- (b) As in the proof in the paper, rank by rank: on the rank `n` base of the topological model,
    --     mapped to `Ω^∞ ku_(p)` by the group-completion map, the zero space of `J` is the classifying
    --     map of the rank `n` fibration.
    -- (c) That map classifies the `p`-localized sphere bundle obtained from the universal rank `n`
    --     complex vector bundle by compactifying its fibres, with its section at infinity.
    ((∃ e : localizedKU ≅ compactifiedKU, IsZeroSectionZigzag localizedBGL compactifiedBGL e) ∧
      (∀ e : localizedKU ≅ compactifiedKU, IsZeroSectionZigzag localizedBGL compactifiedBGL e →
        (kuIsoLocalizedBGL p).hom ≫ e.hom ≫ compactifiedGLJ p q hpq = stableJ p q hpq) ∧
      (∀ grade : ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec 1,
        rankBaseToKuZeroSpace p grade ≫ derivedZeroSpace.map (stableJ p q hpq) =
          (rankBarBaseIso p q hpq grade).inv ≫ rankClassifierToPicard p grade) ∧
      UnaryJClassifiesBorelBundle p) ∧
    -- 2. `J` is invariant under `ψ^q`, and `J` factors through the map `J_q` from the homotopy orbits
    -- `ku_{hψ^q}` of `ψ^q`.
    (∀ e : fractureKU ≅ localizedKU, IsZeroSectionZigzag fractureBGL localizedBGL e →
      ψ[e] ≫ stableJ p q hpq = stableJ p q hpq ∧
      homotopyOrbitInclusionOfIso (fractureAdamsOperation p q) (fractureToKuIso p q e) ≫
        homotopyOrbitJ p q hpq = stableJ p q hpq) ∧
    -- 3. `π₁(ku_{hψ^q}) = ℤ`, generated by the class `homotopyOrbitPiOneGenerator`.
    (∃ φ : (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1}).stableHomotopyGroup 1 ≃+ ℤ,
      φ (homotopyOrbitPiOneGenerator p q hpq) = 1) ∧
    -- 4. `J_q` sends that generator to `q ∈ ℤ_(p)^× = π₁(pic^ev S_(p))`.
    picardPiOneUnitCoordinate (unit_mayUnitVertex p)
      (Spectrum.stableHomotopyGroupMap (evenPicardToPicard p) 1
        (stableHomotopyGroupHoMap 1 (homotopyOrbitJ p q hpq) (homotopyOrbitPiOneGenerator p q hpq))) =
      primeLocalUnit p q hpq
 :=
  sorry

include hpq in
/-- The target of `J` and the operation `ψ^q` in `main` are the ones in the paper. -/
theorem namedObjects :
    -- `J` is the classifier of the topological model followed by a comparison with the even Picard
    -- spectrum `pic^ev S_(p)`; that comparison is a stable equivalence.
    Spectrum.IsStableWeakEquivalence (EvenPicardSpectrum.MayRectification.rectifiedMayToEvenPicard p) ∧
    -- `ψ^q` acts on `π_{2n}(ku_(p)) ≅ ℤ_(p)` as multiplication by `q^n`, for every `n ≥ 0`.
    ∀ e : fractureKU ≅ localizedKU, IsZeroSectionZigzag fractureBGL localizedBGL e →
      ∀ n : ℕ, ∀ x : (kuLocalRankPullback p : Spectrum.{1}).stableHomotopyGroup (2 * (n : ℤ)),
        stableHomotopyGroupHoMap (2 * (n : ℤ)) ψ[e] x = q ^ n • x
 :=
  sorry

/-!
## Reading the statement

The spectra and maps of the theorem are not in Mathlib. They are constructed in this library and the
statement refers to them by name, so checking the statement means reading this file and the
definitions listed here. Paths are relative to `StableAdams/AlgebraicTopology/`. Unqualified names are
in the namespace `StableAdams.PLocalStableAdamsConjecture`.

### Spectra and the stable homotopy category

* `Spectrum` (`GammaSpace/Basic.lean`): sequential spectra of pointed simplicial sets, with levels
  `E n` and structure maps `S¹ ∧ E n ⟶ E (n + 1)`.
* `Spectrum.stableHomotopyGroup E n` (`Spectra/Sequential/StableHomotopyGroup/Basic.lean`): the
  colimit of the homotopy groups `π_{n+k} |E_k|`. `Spectrum.stableHomotopyGroupMap f n` is the induced
  map, and `Spectrum.IsStableWeakEquivalence f` says it is an isomorphism for every `n`.
* `Ho` (`AdamsConjecture/StableJHomomorphism/Defs.lean`): the localization functor from spectra to
  the stable homotopy category, the localization at the stable weak equivalences.
  `stableHomotopyGroupHoMap n f` is the map on stable homotopy groups induced by a morphism `f` of
  the stable homotopy category.
* `kuLocalRankPullback p` (`AdamsConjecture/StableJHomomorphism/Defs.lean`): the spectrum `ku_(p)` of
  the paper, the homotopy pullback of `k ⟶ Hℤ_(p) ⟵ Hℤ`. Here `k` is not the Segal spectrum
  `kuLoc (pUFunctor p)` of the componentwise `p`-localized `Γ`-space of complex vector spaces (whose
  `π₀` is `ℤ`) but `kSup p` (`KTheory/Connective/Localization/RankPullback/CentralFactorization.lean`),
  a spectrum over `Hℤ_(p)` constructed from it. `kuLocalRankPullback p` has the homotopy groups of
  the paper's `ku_(p)`, as abstract groups: `ℤ` in degree `0`, `ℤ_(p)` in each positive even degree,
  `0` otherwise (`StableAdams/StatementChecks.lean`, relative to the repository root).
* `evenPicardSpectrum p` (`Picard/UnitComponent/StableLoopCoordinate.lean`): `pic^ev S_(p)`, the
  homotopy pullback of the rank map `pic S_(p) ⟶ Hℤ` along multiplication by two on `Hℤ`.
  `evenPicardToPicard p` is its projection to `pic S_(p)`.
* `derivedZeroSpace` (`AdamsConjecture/ZeroSpace/ClassicalJ.lean`): the functor `Ω^∞` from the stable
  homotopy category to the homotopy category of simplicial sets.

### The two models of `BGL^top_(p)(ℂ)` and the Adams operation

* `arithmeticFractureBGL` (`AdamsConjecture/StableJHomomorphism/OrbitComparison.lean`): the arithmetic
  fracture square of the comparison between the analytic and the `p`-completed étale `GL`, a `Γ`-space
  with rigid sections. It depends on `wittComplexEmbedding q`, a chosen embedding `W(𝔽̄_q) ⟶ ℂ` with a
  compatible automorphism of `ℂ`, and on three base vertices.
* `componentwisePLocalization p (glDiskRigidSections …)`
  (`AdamsConjecture/FractureSquare/PLocalization/Basic.lean`,
  `AdamsConjecture/ComparisonZigzag/ThreeRows.lean`): the `Γ`-space with rigid sections of the pairs
  `(Dⁿ, GL_n)` of complex analytic spaces, `p`-localized on each rigid section.
* `compactifiedGLRigidSections`
  (`AdamsConjecture/LocalizedBGL/ZeroSection/LocalizedZigzagSpan.lean`): the `Γ`-space with rigid
  sections `BGL^top(ℂ, S)` of Example 3.14, May's construction on the graded topological permutative
  category of the spheres `(ℂⁿ)⁺` with the action of `GL_n(ℂ)`. `compactifiedBGL` above is its
  `p`-localization on each rigid section.
* `reedyZeroSection B` (`AdamsConjecture/JClassifier/ZigzagInvariance.lean`): the zero-section
  `Γ`-space of the Reedy replacement of `B`. `GammaSpace.nabla` (`GammaSpace/Basic.lean`) is Segal's
  spectrum of a `Γ`-space.
* `IsZeroSectionZigzag A B e` (same file): `e` is a composite of the isomorphisms, and their
  inverses, induced by maps that are weak equivalences on every rigid section.
* `fractureToKuIso p q e` (`AdamsConjecture/StableJHomomorphism/SourceComparison.lean`): the
  isomorphism from the spectrum of the fracture model to `ku_(p)`, namely `e` followed by the inverse
  of `kuIsoLocalizedBGL p` (`AdamsConjecture/ClassicalJ/SourceComparison.lean`).
* `fractureAdamsOperation p q` (`AdamsConjecture/AdamsOrbit/Generator/FractureModel.lean`): the
  endomorphism `ψ^q` of the spectrum of the fracture model, induced by the analytic `ψ^q`, the
  completed Frobenius and the chosen automorphism of `ℂ`.
* `hoConjugate ψ s` and `homotopyOrbitInclusionOfIso ψ s`
  (`AdamsConjecture/AdamsOrbit/Generator/DerivedCoequalizer.lean`): for an endomorphism `ψ` of a
  spectrum `R` and `s : Ho R ≅ Ho S`, the conjugate `s⁻¹ ≫ Ho ψ ≫ s` and the composite of `s⁻¹` with
  the map from `R` to `homotopyOrbits ψ`, the homotopy coequalizer of the identity and `ψ`.

### The maps `J` and `J_q`

* `stableJ p q hpq : Ho ku_(p) ⟶ Ho pic^ev S_(p)` (`AdamsConjecture/Statement.lean`): the composite
  of `kuIsoLocalizedBGL p`, the classifier `stableMayClassifier` of the topological model as a
  sectioned fibration with fibres the smash powers of the `p`-local 2-sphere, and
  `mayToEvenPicardHo p`.
* `compactifiedGLJ p q hpq` (`AdamsConjecture/Statement.lean`): the classifier `stableMayClassifier`
  of `compactifiedBGL`, followed by `mayToEvenPicardHo p`. `kuIsoLocalizedBGL p`
  (`AdamsConjecture/ClassicalJ/SourceComparison.lean`) is the comparison of `ku_(p)` with the spectrum
  of the topological model.
* `homotopyOrbitJ p q hpq` (`AdamsConjecture/StableJHomomorphism/OrbitJMap.lean`): the map `J_q`
  from the homotopy orbits of `fractureAdamsOperation p q`, namely `homotopyOrbitMayClassifier`
  followed by `mayToEvenPicardHo p`.

### The remaining names, by clause

1. `Vec 1` (`GammaSpace/RigidSection/Basic.lean`) is the type of ranks, `ℕ`. For a rank `n`
   (`AdamsConjecture/ZeroSpace/ClassicalJ.lean`):
   * `rankBase p n` is the rank `n` component of the level-one space of the `Γ`-space
     `reedyZeroSection localizedBGL`, a model of `(BGL_n(ℂ))_(p)`. `rankBaseToKuZeroSpace p n` maps it
     to `Ω^∞ ku_(p)` by the group-completion map of that `Γ`-space followed by `kuIsoLocalizedBGL p`.
   * `rankBar p n` is the two-sided bar construction `support ↦ B(X^support, G, P)` of Theorem A.3 for
     the rank `n` fibration, with total space at the full support and base at the zero support.
     `rankBarBaseIso` identifies its base with `rankBase p n` in the homotopy category of spaces, by
     the bar evaluation and the unit `K ⟶ Sing |K|`.
   * `rankClassifierToPicard p n` is the classifier `frameJ` of the bar model on its base, which
     forgets the principal coefficient `P`, followed by the map to `Ω^∞ pic^ev S_(p)`.

   `UnaryJClassifiesBorelBundle p` (`AdamsConjecture/ClassicalJ/LocalizedBorelBundle.lean`) says, for
   every rank `n`: the rank `n` fibration of the topological model with its section is connected to
   the `p`-localized Borel construction of `GL_n(ℂ)` on the sphere `(ℂⁿ)⁺`, with its section at
   infinity (`localizedBorelDiagram`), by a zigzag of maps of sectioned diagrams that are weak
   equivalences on total spaces and on bases (`SectionedDiagramZigzag`); the bar evaluation is such a
   map; and the square formed by the classifier and the two projections to the base is homotopy
   cartesian.
3. `homotopyOrbitPiOneGenerator p q hpq` (`AdamsConjecture/AdamsOrbit/Generator/ClosingEdge.lean`) is
   the class of the closing loop at a rank-one vertex, in `π₁` of
   `homotopyOrbits (fractureAdamsOperation p q)`, the homotopy orbits defined above.
4. `picardPiOneUnitCoordinate` (`Picard/UnitComponent/StableLoopCoordinate.lean`) reads a class of
   `π₁(pic S_(p))` as a unit of `ℤ_(p)`, and `primeLocalUnit p q hpq`
   (`AdamsConjecture/StableJHomomorphism/PrimeUnit.lean`) is `q` as a unit of `ℤ_(p)`.

In `namedObjects`, `rectifiedMayToEvenPicard p`
(`AdamsConjecture/PicardComparison/EvenDegree/StableLegs.lean`) is the right leg of the roof
`mayToEvenPicardHo p`. Its source is the spectrum `mayApex p` of a rectification of the `Γ`-space of
self-equivalences of smash powers of the `p`-local 2-sphere, and its target is `evenPicardSpectrum p`.
The left leg of the roof, from `mayApex p` to the spectrum of that `Γ`-space, is a stable equivalence
(`sphereMayOperatorBarToZeroSection_weak`), which the definition of `mayToEvenPicardHo p` uses.

## What the statement does and does not assert

* The clauses involving `ψ^q` hold for every comparison `e` of the two models, and the setup clause
  says that one exists. `ψ^q` acts on `ku_(p)` only in the stable homotopy category, through such an
  `e`, and the homotopy orbits are formed on the fracture model.
* The source `ku_(p)` enters through `kuIsoLocalizedBGL p`, an explicit composite of isomorphisms
  induced by maps of `Γ`-spaces and by the comparison with the rank pullback. It cancels in every
  clause, so the statement concerns the spectrum of the topological model. No clause constrains this
  isomorphism; that it is the natural comparison rests on its construction. `ku_(p)` also enters
  through its homotopy groups in `namedObjects`.
* Clause 1 expresses that `J` lifts the classical `J : ℤ × BU_(p) → Pic^ev S_(p)`.
  * Part (a) is Theorem 5.10 and the definition of `J` in the paper: the fibration that `J` classifies
    is the `p`-localization of the compactified universal bundles of Example 3.14, as a `Γ`-space with
    rigid sections, and `J` is its classifier under every comparison.
  * Parts (b) and (c) are the rank-by-rank statement in the proof of the theorem: on the rank `n`
    base, `Ω^∞ J` is the classifying map of the rank `n` fibration, and that fibration is the
    `p`-localized Borel sphere bundle with its section. Part (b) is stated on the rank `n` component
    of the `Γ`-space of the topological model itself; the bar model enters only through
    `rankBarBaseIso`.
  * The paper then identifies `Ω^∞ ku_(p)` with `ℤ × BU_(p)` as the group completion of the
    classifying spaces of all ranks; that identification is not part of the statement.
  * The comparisons in parts (a) and (c) are asserted to exist. The statement does not name them, and
    it does not say that the equivalence of bases in (c) is the one induced by a comparison in (a).
  * In part (c) the homotopy cartesian square is the one over the projections; compatibility of the
    bar classifier with the sections is not stated.
* In clause 2, invariance follows from the factorization (`homotopyOrbitInclusionOfIso_adams`), and
  it also holds with any self-equivalence of the fracture model in place of
  `fractureAdamsOperation p q`, by naturality of the classifier, as in the paper.
* `homotopyOrbitJ` is the paper's canonical factorization by construction. On the rigid-bar
  `Γ`-space of the fracture model, the classifier is invariant under the Adams map as an equation of
  maps of `Γ`-spaces (`original_rf_may_classifier_adams`,
  `AdamsConjecture/JClassifier/AdamsInvariance.lean`), and `homotopyOrbitJ` is the map that this
  strict invariance induces on the homotopy coequalizer (`endomorphismDerivedInvariant`, used in
  `homotopyOrbitMayClassifier`, `AdamsConjecture/AdamsOrbit/Classifier.lean`), followed by
  `mayToEvenPicardHo p`. Canonicity is not a separate clause: in the stable homotopy category a
  factorization through a homotopy coequalizer is not unique, so it cannot be stated as uniqueness.
* Clauses 3 and 4 are the last sentence of the theorem: `π₁(ku_{hψ^q}) ≅ ℤ` with the class
  `homotopyOrbitPiOneGenerator` as a generator, and `J_q` sends that class to `q`. The coordinate
  `picardPiOneUnitCoordinate` fixes one of the two natural identifications of `π₁(pic^ev S_(p))` with
  `ℤ_(p)^×`, which differ by inversion; the paper does not specify one.
* The second part of `namedObjects` holds for conjugation of `fractureAdamsOperation p q` by any
  isomorphism, so it calibrates `ψ^q` on homotopy groups; it does not by itself determine the map.
  Since `π_{2n}(ku_(p)) ≅ ℤ_(p)` for `n ≥ 1`, it is not vacuous, and `ψ^q` is not the identity
  (`adamsOperation_ne_id`).
* `StableAdams/StatementChecks.lean` (relative to the repository root) proves that the named objects
  are not degenerate: the homotopy groups of `ku_(p)` as abstract groups, connectivity and `π₀` of
  `pic^ev S_(p)`, that
  the coordinate in clause 4 is a bijection onto `ℤ_(p)^×`, that the Picard spectrum is formed in a
  homotopy category with `End(𝟙) ≅ ℤ_(p)`, that `q ≠ 1`, that `J_q` is nonzero on the generator, and
  that `ψ^q` is not the identity. These checks do not determine `J`, `J_q` or `ψ^q`, whose meaning
  rests on their constructions.
* The library proves that `main` is equivalent to clause 4
  (`plac_target_iff_namedOrbit_coordinate`, `AdamsConjecture/GeneratorReduction.lean`): the other
  clauses are theorems about the definitions.
* These are chosen by `Classical.choice`: `wittComplexEmbedding q`; the vertex and closing loop in
  `homotopyOrbitPiOneGenerator`; and, in `picardPiOneUnitCoordinate`, a path to the unit vertex, an
  isomorphism of the unit vertex with the unit object (`unitImageIso`) and a quasi-inverse of an
  equivalence of homotopy categories (`lamEquiv`). The class of the generator does not depend on the
  vertex and loop (`kappa_closing_stableTrace_at`). The coordinate does not depend on the path
  (`stableTrace_fundamental_transport_to_zero`) or on the isomorphism
  (`origUnitEndCoord_eq_coordWith`), because `End(𝟙) ≅ ℤ_(p)` is commutative. The same reasoning
  applies to the quasi-inverse; the library does not state that.
-/

end StableAdams
