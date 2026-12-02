# Statement review: Sections 2, 3 and 5

Review of whether `StableAdams.main` and `StableAdams.namedObjects`
(`Challenge/StableAdamsChallenge.lean` at 17f7cba) say what Theorem 5.12 of the paper says.
It covers the objects of the statement that come from Sections 2–3 (Γ-spaces, graded topological
permutative categories, rigid sections) and from Section 5 (Adams operations, the arithmetic fracture
square, ku_(p), the Picard spectrum, homotopy orbits). Section 4 (étale homotopy types) is covered
only where its objects enter the statement directly.

**Reference.** P. Bhattacharya, N. Kitchloo, *The p-local stable Adams conjecture: Erratum*,
arXiv:1803.11014v5 (24 Feb 2026). Numbering and page numbers below refer to that version. If the
formalization follows a later manuscript, page numbers may differ.

**Method.** Two independent read-throughs of the statement, of `StableAdams/StatementChecks.lean`
and of the definition chains of every named object, each compared with the paper. Where they
disagreed, the point was settled by reading the Lean source and the paper directly. Paths below are
relative to `StableAdams/AlgebraicTopology/` unless they start with `StableAdams/`.

## Conclusion

Nothing found changes the meaning of Theorem 5.12. Two places where the formal statement was weaker
than the paper are strengthened in this PR (§1). The remaining differences are listed in §2–§3;
none of them makes a clause vacuous.

## 1. Strengthened in this PR

| | Before | After | Why |
|---|---|---|---|
| S1, clause 1(b) | `frameJ` commutes with the projections to the base, and that square is homotopy cartesian. The challenge notes said section compatibility was not stated. | `frameJ` also commutes, strictly, with the sections (the inclusions of the zero support): new lemma `rigidDiagram_frameJ_section`, a new conjunct of `UnaryJClassifiesBorelBundle`. | The paper classifies *sectioned* fibrations (Def 3.17, Thm A.3), and the README says the rank-n statement holds "section included". Without the sections, the section at infinity, which is what makes J the J-homomorphism, does not enter the statement. |
| S2, `namedObjects` | No clause constrained `kuIsoCompactifiedBGL p`. | New second part: `kuIsoCompactifiedBGL p` carries the model's own integral rank map to `kuUnderlineToHZ p`, i.e. it is an identification over Hℤ (`kuIsoCompactifiedBGL_integral`). | This is the identification of ku_(p) with the spectrum of the Γ-space in the proof of Thm 5.12 (p. 41). The rank map is defined from the model alone, so the clause is not circular, and it rules out comparisons that scramble π₀. |

Checked: full build of the library, Challenge and Solution; `#print axioms` for `main` and
`namedObjects` gives `propext, Classical.choice, Quot.sound`; the Challenge and Solution statements
are identical. Comparator was not run.

## 2. Matches the paper

| Paper | Lean | Verdict |
|---|---|---|
| Def 2.1 Γ-spaces, specialness (p. 6) | `GammaSpace`, `IsSpecial` (`GammaSpace/Basic.lean`) | matches |
| Defs 2.4–2.6 spectra, Segal's ∇ (p. 7) | `Spectrum`, `nabla` | matches |
| Def 2.3 Γ-spaces over 𝒩 | `GradedGamma` | equivalent, proved (`ofOverNat`) |
| Construction 3.3, Def 3.4, Thm 3.2 | `MayObj`, `maySingGamma`, `maySingGamma_isSpecial` | matches |
| Def 3.5 | `GradedTPC` | matches; see §3.1 |
| Lemma 3.7 | `fiberIso` | equivalent, proved |
| Lemma 3.8 | `mayGraded` (`rank_reindex`), `reindexK`, `fiberIso_act`, `LabT_pullback` | proved; the singleton formulas only in the discrete case |
| Defs 3.9, 3.11 rigid sections | `RigidSubset`, `rigidImage`, `RigS`, `RigSHom`, `RigSObj.IsEquiv` | matches |
| Thm 3.12 | `mayRigS` | matches for a narrower class, see §3.1 |
| Ex 3.14 | `glTPC`, `compactifiedGLRigidSections` | matches |
| Ex 3.16 | zero section of `BG_X(X)` ≅ `BG_X`: `mayZeroSectionLabelIso` (`AdamsConjecture/PicardComparison/Zigzag/RectifiedTotal.lean`) | proved |
| Remark 1, p-localization in Thm 5.10 | `componentwisePLocalization`, `pUFunctor` | localization proved for simply connected spaces of finite type; hypotheses proved for the sections used |
| Def 5.1, Remark 21 | `psiAFSTop`, `wittComplexEmbedding q`: ψ∘ι = ι∘F with F the Witt lift of x ↦ x^q; étale nodes use ψ⁻¹ as on p. 32 | matches |
| Def 5.9 | `afsObj`, `arithmeticFractureBGL` | matches (each section is the homotopy pullback) |
| Thm 5.10 | setup clause, `IsZeroSectionZigzag`, `fractureAdamsOperation` | matches |
| Remark 24 | `namedObjects`: ψ^q acts on π₂ₙ by qⁿ | matches |
| hCE, J_q, p. 39 ("we may make a canonical choice for Jq") | `homotopyOrbits`, `homotopyOrbitJ`; the Γ-level choice equals the map used (`endomorphismDerivedInvariant_compare`) | matches |
| Thm 5.11 | `homotopyOrbitPiOneGenerator`, `picardPiOneUnitCoordinate`, `primeLocalUnit` | the Lean clause implies the paper's; since q ≠ q⁻¹ in ℤ_(p), no change of convention makes it trivial |
| pic^ev S_(p), pp. 1–2 | `evenPicardSpectrum` (pullback along ×2) | matches |

## 3. Differences left open (low severity)

1. **Def 3.5 / Thm 3.12.** `mayRigS` assumes `ConstantSymmetry` (the label of σ is one constant
   unit per pair of grades) and `PointedLabels` (Gᵢ fixes the basepoint of Xᵢ). The second is the
   paper's assumption in the proof of Thm 3.12 (p. 16). The first is weaker than Remark 8 (σ is a
   block permutation in Σᵢ ⊂ Gᵢ), which the paper asserts for all later examples. Both are proved
   for every instance used. Thm 3.12 is formalized for a narrower class than the paper states.
2. **Def 3.17(3).** `IsSectioned.structuralSmash` uses the strict pushout, the paper the homotopy
   pushout (cf. Remark 9). It enters only as a hypothesis, proved for the instance, and does not
   change which map J is.
3. **Ex 3.16, topology.** The topology on G(|Xⁱ|) is the compact-test one. Only continuity from the
   paper's k-ified compact-open topology is proved (`continuous_ofPT`); the converse is not, and the
   spaces are not locally compact. The target is pinned down by the first part of `namedObjects`.
4. **Clause 1, beyond S1.** Ω^∞ku_(p) ≃ ℤ × BU_(p) is not stated (the clause is rank by rank, as in
   the proof). The target is May's `BG_X(X)` without the r-replacement of Def A.2, and its
   universality is not stated.
5. **Ex 3.15 and Lemma 5.8.** The fracture model is built through points of schemes, not as the
   graded topological permutative category N(F, Y) of Ex 3.15, and Lemma 5.8 has no counterpart; the
   comparison goes through the disk model. The setup clause still asserts the comparison of the two
   models, and ψ^q is calibrated by `namedObjects`.
6. **Picard side.** It is not proved that the category in which `pic S_(p)` is formed is that of
   S_(p)-modules, nor that `rankSpectrum` is the Postnikov approximation. Homotopy groups are
   calibrated in `StableAdams/StatementChecks.lean`. The paper uses two descriptions of pic^ev
   (pp. 1–2 and p. 41); Lean uses the first.
7. **Base vertices** of the fracture model are fixed; no independence lemma.
8. **Attribution.** README, the challenge file and docstrings cite "Kitchloo"; arXiv v5 is by
   Bhattacharya and Kitchloo. Left unchanged here pending the reference manuscript.
