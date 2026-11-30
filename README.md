[![](logo.svg)](https://axiommath.ai/)

# The p-local Stable Adams Conjecture

This is a Lean formalization of Theorem 5.12 of *The $p$-local stable Adams conjecture*
by Nitu Kitchloo.

Dean Cureton directed the formalization at Axiom Math. AI agents wrote the proofs
and the Lean code, following the argument of the paper.

## Main Result

**Theorem 5.12.** Let $p \neq q$ be primes. The classical $p$-local $J$-homomorphism

$$
J : \mathbb{Z} \times BU_{(p)} \longrightarrow \mathrm{Pic}^{ev}\, \mathbb{S}_{(p)}
  = \Omega^{\infty}\, \mathrm{pic}^{ev}\, \mathbb{S}_{(p)}
$$

lifts to a stable map

$$
\underline{J} : \underline{ku}_{(p)} \longrightarrow \mathrm{pic}^{ev}\, \mathbb{S}_{(p)}
$$

that is invariant under precomposition with the Adams operation $\psi^q$. More
precisely, $\underline{J}$ factors through a map

$$
\underline{J}_q : \underline{ku}_{h\psi^q} \longrightarrow \mathrm{pic}^{ev}\, \mathbb{S}_{(p)}
$$

from the homotopy coequalizer of the action of $\psi^q$ on $\underline{ku}_{(p)}$ ,
and $\underline{J}_q$ sends a generator of $\pi_1(\underline{ku}_{h\psi^q}) = \mathbb{Z}$
to $q \in \mathbb{Z}_{(p)}^{\times} = \pi_1(\mathrm{pic}^{ev}\, \mathbb{S}_{(p)})$.

The formal proof uses only Lean's three standard axioms: `propext`,
`Quot.sound`, and `Classical.choice`.

See [§Formal Challenge](#formal-challenge) for the formal statement and
verification instructions.

## Dependencies

This project depends on:

* [Mathlib](https://github.com/leanprover-community/mathlib4).
* [Tau Ceti](https://github.com/TauCetiProject/TauCeti).

It also includes code adapted from Mathlib, Tau Ceti and:

* [jzxia/WhiteheadTheorem](https://github.com/jzxia/WhiteheadTheorem), by way of
  [Vilin97/lean-pool](https://github.com/Vilin97/lean-pool):
  cubes, cofibrations and CW complexes.
* [Vilin97/homotopy-groups-lean](https://github.com/Vilin97/homotopy-groups-lean):
  relative homotopy groups.
* [SauersML/group-approximation](https://github.com/SauersML/group-approximation):
  projections and $K_0$.
* A Lean formalization of parts of the Stacks Project: hypercoverings and
  coskeleta.
* Files by Jeffrey Li on the Eilenberg–Zilber theorem, and by Chris Elliott
  (Resolution) on convergent power series and Weierstrass preparation.

The original copyright and author notices are kept in the source files.

## Formal Challenge

[Challenge/StableAdamsChallenge.lean](Challenge/StableAdamsChallenge.lean)
states the theorem in full as `StableAdams.main`, with a guide to every
constant in the statement.
[Solution/StableAdamsSolution.lean](Solution/StableAdamsSolution.lean) proves
it, using the library's [main theorem](StableAdams/Main.lean).

The spectra and maps of the statement are constructed in this library, not in
Mathlib, so the challenge file imports their definitions. Checking the
statement means reading the challenge file and the definitions it lists. For
each pair of primes $p \neq q$ the statement has nine clauses. Three are the
assertions of the theorem. The other six relate the maps and spectra in it to
the classical $J$ on $\mathbb{Z} \times BU_{(p)}$, the even Picard spectrum,
and the Adams operation; two of them hold by definition, and the challenge
file says which.

To build:

```sh
lake exe cache get
lake build
```

To run comparator:

```sh
lake comparator --config comparator.json
```

Comparator replays the whole proof in the kernel on one core, which takes
about an hour and forty minutes.
