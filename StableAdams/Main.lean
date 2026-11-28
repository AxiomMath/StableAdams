module

public import StableAdams.AlgebraicTopology.AdamsConjecture.Statement
import StableAdams.AlgebraicTopology.AdamsConjecture.MainTheorem

public section

namespace StableAdams

/-- **Theorem PLAC** (Kitchloo, Theorem 5.12): the `p`-local stable Adams conjecture, for all primes
`p ≠ q`. -/
theorem stableAdamsConjecture : PLocalStableAdamsConjecture.StableAdamsConjecture :=
  PLocalStableAdamsConjecture.stableAdamsConjecture

end StableAdams
