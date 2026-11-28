module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The prime ideal of a complex point

* `ptPrime u`: the kernel of a complex point `u : AffPt S`, a prime ideal of `S`.
-/

noncomputable section

open Set Filter Topology IsLocalRing

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {S : Type} [CommRing S] [IsDomain S] [Algebra ℂ S] [IsDedekindDomain S]

/-- The prime of a complex point. -/
abbrev ptPrime (u : AffPt S) : Ideal S := RingHom.ker (u : S →+* ℂ)

instance (u : AffPt S) : (ptPrime u).IsPrime := RingHom.ker_isPrime _

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
