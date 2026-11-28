module

public import StableAdams.AlgebraicTopology.AdamsConjecture.Statement

/-!
# The `p`-local stable Adams conjecture: statement

**Theorem** (Kitchloo, *The `p`-local stable Adams conjecture*, Theorem 5.12). Let `p ≠ q` be primes.
The classical `p`-local `J`-homomorphism `J : ℤ × BU_(p) → Pic^ev S_(p) = Ω^∞ pic^ev S_(p)` lifts to a
stable map `J : ku_(p) → pic^ev S_(p)` that is invariant under precomposition with the Adams operation
`ψ^q`. More precisely, `J` factors through a map `J_q : ku_{hψ^q} → pic^ev S_(p)` from the homotopy
coequalizer of `ψ^q` acting on `ku_(p)`, and `J_q` sends a generator of `π₁(ku_{hψ^q}) = ℤ` to
`q ∈ ℤ_(p)^× = π₁(pic^ev S_(p))`.

This file states the theorem as `StableAdams.main`; `Solution/StableAdamsSolution.lean` proves it. The
statement is the unfolding of `StableAdams.PLocalStableAdamsConjecture.StableAdamsConjecture`.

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
  the paper's `ku_(p)`: `ℤ` in degree `0`, `ℤ_(p)` in each positive even degree, `0` otherwise
  (`StableAdams/StatementChecks.lean`, relative to the repository root).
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
* `homotopyOrbitJ p q hpq` (`AdamsConjecture/StableJHomomorphism/OrbitJMap.lean`): the map `J_q`
  from the homotopy orbits of `fractureAdamsOperation p q`, namely `homotopyOrbitMayClassifier`
  followed by `mayToEvenPicardHo p`.

### The remaining names, by conjunct

3. `homotopyOrbitPiOneGenerator p q hpq` (`AdamsConjecture/AdamsOrbit/Generator/ClosingEdge.lean`) is
   the class of the closing loop at a rank-one vertex, in `π₁` of
   `homotopyOrbits (fractureAdamsOperation p q)`, the homotopy orbits defined above.
4. `picardPiOneUnitCoordinate` (`Picard/UnitComponent/StableLoopCoordinate.lean`) reads a class of
   `π₁(pic S_(p))` as a unit of `ℤ_(p)`, and `primeLocalUnit p q hpq`
   (`AdamsConjecture/StableJHomomorphism/PrimeUnit.lean`) is `q` as a unit of `ℤ_(p)`.
5. `UnaryJIsBorelClassifier p` (`AdamsConjecture/ClassicalJ/LocalizedBorelBundle.lean`): for every
   rank `n`, the `p`-localized Borel construction of `GL_n(ℂ)` on the sphere `(ℂⁿ)⁺` is weakly
   equivalent, as a map of spaces, to the fibration classified by the rank `n` part of the classifier.
6. `rectifiedMayToEvenPicard p` (`AdamsConjecture/PicardComparison/EvenDegree/StableLegs.lean`): the
   map from the spectrum of the `Γ`-space of self-equivalences of smash powers of the `p`-local
   2-sphere to `evenPicardSpectrum p`; it is the right leg of `mayToEvenPicardHo p`.
7. `Vec 1` (`GammaSpace/RigidSection/Basic.lean`) is the type of ranks, `ℕ`. `frameBarToKuZeroSpace`
   and `gradewiseUnstableJ` (`AdamsConjecture/ZeroSpace/ClassicalJ.lean`) map the classifying space of
   rank `n` to `Ω^∞ ku_(p)` and, by the unstable classifying map, to `Ω^∞ pic^ev S_(p)`.

## What the conjuncts do and do not assert

* The statement holds for every comparison `e` of the two models, and the first conjunct says that
  one exists. `ψ^q` acts on `ku_(p)` only in the stable homotopy category, through such an `e`, and
  the homotopy orbits are formed on the fracture model.
* `kuIsoLocalizedBGL p` cancels in every conjunct, so the statement concerns the spectrum of the
  topological model; `ku_(p)` enters through that isomorphism, which no conjunct constrains, and
  through the homotopy groups in conjunct 8.
* Conjunct 1 follows from conjunct 2 (`homotopyOrbitInclusionOfIso_adams`). It also holds with any
  self-equivalence of the fracture model in place of `fractureAdamsOperation p q`, by naturality of
  the classifier, as in the paper.
* Conjuncts 3 and 4 are the last sentence of the theorem: `π₁(ku_{hψ^q}) ≅ ℤ` with the class
  `homotopyOrbitPiOneGenerator` as a generator, and `J_q` sends that class to `q`.
* That `J` lifts the classical `J : ℤ × BU_(p) → Pic^ev S_(p)` is expressed rank by rank, as in the
  proof of the theorem in the paper: on the classifying space of each rank `n` in the topological
  model, `Ω^∞ J` is the unstable classifier (conjunct 7), which classifies the `p`-localized Borel
  sphere bundle up to weak equivalence of maps (conjunct 5), and the target model is the even Picard
  spectrum (conjunct 6). The statement does not identify `Ω^∞ ku_(p)` with `ℤ × BU_(p)` compatibly
  with these rank-`n` maps, that is, as the group completion of the classifying spaces of all ranks.
* Conjunct 5 determines the rank-`n` classifier only up to self-equivalences of the base, and its
  second clause is an identity proved for every input (`frameBaseJ_eq_zeroMayClassifierGrade`).
* Conjunct 8 holds for conjugation of `fractureAdamsOperation p q` by any isomorphism, so it
  calibrates `ψ^q` on homotopy groups; it does not by itself determine the map. Since
  `π_{2n}(ku_(p)) ≅ ℤ_(p)` for `n ≥ 1`, it is not vacuous, and `ψ^q` is not the identity
  (`adamsOperation_ne_id`).
* `StableAdams/StatementChecks.lean` collects checks that the named objects are not degenerate: the
  homotopy groups of `ku_(p)`, connectivity and `π₀` of `pic^ev S_(p)`, that the coordinate in
  conjunct 4 is a bijection onto `ℤ_(p)^×`, that the Picard spectrum is formed in a homotopy
  category with `End(𝟙) ≅ ℤ_(p)`, that `q ≠ 1`, that `J_q` is nonzero on the generator, and that
  `ψ^q` is not the identity. They do not determine `J`, `J_q` or `ψ^q`.
* The library proves that the whole statement is equivalent to conjunct 4
  (`plac_target_iff_namedOrbit_coordinate`, `AdamsConjecture/GeneratorReduction.lean`): the other
  conjuncts are theorems about the definitions.
* `wittComplexEmbedding q`, the vertex and closing loop in `homotopyOrbitPiOneGenerator`, and a path
  in `picardPiOneUnitCoordinate` are chosen by `Classical.choice`.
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
 := by
  sorry

end StableAdams
