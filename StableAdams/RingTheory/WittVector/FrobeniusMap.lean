module

public import Mathlib.RingTheory.WittVector.Frobenius

@[expose] public section

namespace StableAdams.WittFrobeniusTeichmuller

theorem witt_frobenius_coefficient_naturality.{u}
    (q : ℕ) [Fact q.Prime] (R : Type u) [CommRing R] [CharP R q] :
    (WittVector.frobenius : WittVector q R →+* WittVector q R) =
      WittVector.map (_root_.frobenius R q) :=
  WittVector.frobenius_eq_map_frobenius q

end StableAdams.WittFrobeniusTeichmuller
