/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import StableAdams.AlgebraicTopology.Hurewicz.Cubical.IsomorphismUniverseOne
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-
Adapted from Tau Ceti (Apache 2.0) at da4d8dc48847cea93910477b85cf0cd427f169b3,
`TauCeti/AlgebraicTopology/Homotopy/Hurewicz/Comparison.lean`.
-/

/-!
# The cubical Hurewicz equivalence in singular homology

For an `(n + 1)`-connected pointed space, the cubical Hurewicz homomorphism in degree `n + 2`
is an additive equivalence.  The natural chain-homotopy equivalence between simplicial and
normalized cubical singular chains transports this to an equivalence with ordinary singular
homology (`cubicalHurewiczSingularHomologyAddEquiv`).

Its forward map is the cubical Hurewicz homomorphism (`cubicalHurewiczAddEquiv`) followed by the
inverse of the cubical--simplicial comparison `singularCubicalHomologyIso`.  It supplies the
degree-`n + 2` singular homology isomorphism, while
`TauCeti.isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup` supplies the positive
lower-degree vanishing.

The inductive Hurewicz criterion
`TauCeti.subsingleton_homotopyGroup_of_isZero_homology_singularChains` shows that a simply
connected space with vanishing integral singular homology in degrees at least two has trivial
homotopy groups in every degree.

## References

* S. Eilenberg, *Singular homology theory*, Ann. of Math. (2) 45 (1944), 407--447.
* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapters II and VII.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 4.32.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open scoped Topology Topology.Homotopy

namespace StableAdams.McDuffSegalGroupCompletion.Higher

open HomotopyGroup

attribute [local instance 0] ULift.module ULift.smulLeft

open TauCeti

variable {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y} {n : ℕ}

/-- **The cubical Hurewicz equivalence with ordinary singular homology.** If
`πₖ(X, x)` is trivial for every `k < n + 2`, then `πₙ₊₂(X, x)` is additively equivalent to
degree-`n + 2` singular homology with integer coefficients.  Its forward map is the cubical
Hurewicz homomorphism followed by the inverse cubical--simplicial homology comparison. -/
def cubicalHurewiczSingularHomologyAddEquiv
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Additive (HomotopyGroup (Fin (n + 2)) X x) ≃+
      ((singularChains (ULift.{1} ℤ)).obj (TopCat.of X)).homology (n + 2) :=
  (cubicalHurewiczAddEquiv hX).trans
    (singularCubicalHomologyIso (ULift.{1} ℤ) (TopCat.of X) (n + 2)).symm.toLinearEquiv.toAddEquiv

end StableAdams.McDuffSegalGroupCompletion.Higher
