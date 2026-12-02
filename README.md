[![](logo.svg)](https://axiommath.ai/)

# The p-local Stable Adams Conjecture

This is a Lean formalization of Theorem 5.12 of *The $`p`$-local stable Adams conjecture* by Nitya Kitchloo.

## Main Result

**Theorem 5.12.** Let $`p \neq q`$ be primes. The classical $`p`$-local $`J`$-homomorphism

$$
J : \mathbb{Z} \times BU_{(p)} \longrightarrow \mathrm{Pic}^{ev}\, \mathbb{S}_{(p)}
  = \Omega^{\infty}\, \mathrm{pic}^{ev}\, \mathbb{S}_{(p)}
$$

lifts to a stable map

$$
\underline{J} : \underline{ku}_{(p)} \longrightarrow \mathrm{pic}^{ev}\, \mathbb{S}_{(p)}
$$

that is invariant under precomposition with the Adams operation $`\psi^q`$. More precisely, $`\underline{J}`$ admits a canonical factorization through a map

$$
\underline{J}_q : \underline{ku}_{h\psi^q} \longrightarrow \mathrm{pic}^{ev}\, \mathbb{S}_{(p)}
$$

from the homotopy coequalizer of the action of $`\psi^q`$ on $`\underline{ku}_{(p)}`$, and $`\underline{J}_q`$ sends a generator of $`\pi_1(\underline{ku}_{h\psi^q}) = \mathbb{Z}`$ to $`q \in \mathbb{Z}_{(p)}^{\times} = \pi_1(\mathrm{pic}^{ev}\, \mathbb{S}_{(p)})`$.

The formal proof uses only Lean's three standard axioms: `propext`, `Quot.sound`, and `Classical.choice`.

See [§Formal Challenge](#formal-challenge) for the formal statement and verification instructions.

## Dependencies

This project depends on:

* [Mathlib](https://github.com/leanprover-community/mathlib4).
* [Tau Ceti](https://github.com/TauCetiProject/TauCeti).

It also includes code adapted from Mathlib, Tau Ceti and:

* [jzxia/WhiteheadTheorem](https://github.com/jzxia/WhiteheadTheorem), by way of [Vilin97/lean-pool](https://github.com/Vilin97/lean-pool): cubes, cofibrations and CW complexes.
* [Vilin97/homotopy-groups-lean](https://github.com/Vilin97/homotopy-groups-lean): relative homotopy groups.
* [SauersML/group-approximation](https://github.com/SauersML/group-approximation): projections and $`K_0`$.
* A Lean formalization of parts of the Stacks Project: hypercoverings and coskeleta.
* Files by Jeffrey Li on the Eilenberg–Zilber theorem, and by Chris Elliott (Resolution) on convergent power series and Weierstrass preparation.

The original copyright and author notices are kept in the source files.

## Formal Challenge

[Challenge/StableAdamsChallenge.lean](Challenge/StableAdamsChallenge.lean) states the theorem as `StableAdams.main`, with one clause for each part of Theorem 5.12:

1. $`\underline{J}`$ lifts the classical $`J`$. It is the classifier of the $`p`$-localization of the compactified universal bundles of Example 3.14 of the paper. As in the proof in the paper, this is also stated rank by rank: on the classifying space of rank $`n`$, the zero space of $`\underline{J}`$ is the classifying map of the $`p`$-localized compactified universal bundle of rank $`n`$, section included.
2. $`\underline{J}`$ is invariant under $`\psi^q`$ and factors through $`\underline{J}_q`$.
3. $`\pi_1(\underline{ku}_{h\psi^q}) = \mathbb{Z}`$, with a named generator.
4. $`\underline{J}_q`$ sends that generator to $`q`$.

The Adams operation is defined on one model of $`\underline{ku}_{(p)}`$, the fracture square, and $`\underline{J}`$ on another, the $`p`$-localization of the $`\Gamma`$-space of Example 3.14 of the paper, so a further clause says that the two models can be compared (Theorem 5.10 of the paper). A second theorem, `StableAdams.namedObjects`, identifies the target of $`\underline{J}`$ with the even Picard spectrum, shows that the comparison of $`\underline{ku}_{(p)}`$ with the spectrum of the second model is compatible with the maps to $`H\mathbb{Z}`$, and shows that $`\psi^q`$ acts on $`\pi_{2n}(\underline{ku}_{(p)})`$ by $`q^n`$. [Solution/StableAdamsSolution.lean](Solution/StableAdamsSolution.lean) proves both theorems.

The spectra and maps in the statement are constructed in this library, not in Mathlib. The end of the challenge file lists them and says what the statement does and does not assert, and [StableAdams/StatementChecks.lean](StableAdams/StatementChecks.lean) proves that they are not degenerate.

To build:

```sh
lake exe cache get
lake build
```

To run comparator:

```sh
lake comparator --config comparator.json
```

Comparator replays the whole proof in the kernel on one core, which takes about an hour and forty minutes.
