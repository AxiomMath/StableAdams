module

public import StableAdams.AlgebraicTopology.AdamsConjecture.Statement
import StableAdams.AlgebraicTopology.AdamsConjecture.MainTheorem

public section

namespace StableAdams

/-- **Theorem PLAC** (Kitchloo, Theorem 5.12): the `p`-local stable Adams conjecture, for all primes
`p ≠ q`. -/
theorem stableAdamsConjecture : PLocalStableAdamsConjecture.StableAdamsConjecture :=
  PLocalStableAdamsConjecture.stableAdamsConjecture

/-- The objects named in Theorem PLAC: the target of `J` is the even Picard spectrum of the `p`-local
sphere, and `ψ^q` acts on `π_{2n}(ku_(p))` by `q^n`. -/
theorem stableAdamsNamedObjects : PLocalStableAdamsConjecture.NamedObjects :=
  PLocalStableAdamsConjecture.namedObjects

end StableAdams
