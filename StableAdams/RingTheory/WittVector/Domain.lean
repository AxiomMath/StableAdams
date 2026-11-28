module

public import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.Tactic.TypeStar

@[expose] public section

namespace StableAdams

theorem witt_integral_domain (q : ℕ) [Fact q.Prime] (R : Type*)
    [CommRing R] [IsDomain R] [CharP R q] : IsDomain (WittVector q R) :=
  inferInstance

end StableAdams
