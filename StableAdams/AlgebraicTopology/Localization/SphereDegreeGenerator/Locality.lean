module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.ExtensionAdjunction
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.RestrictionFibration
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.RestrictionWeakEquivalence

@[expose] public section

/-!
# The generator test: RLP against `J` is `S`-locality in higher degrees

For any pointed `Z`, having
the right lifting property against every member of `J` is equivalent to `Z` being `S`-local in
higher degrees.

Route: by the pushout-product adjunction, the RLP against all
`j_{s,n,k}` (`k ≥ 0`) says that `i_{s,n}^* : Map_*(B_{s,n}, Z) → Map_*(S^n, Z)` lifts every disk
boundary (`hasExtensions_jMap_iff`); by the disk criterion `Serre.hasRLPSet_cubeBoundary_iff` this
is "Serre fibration and weak equivalence"; restriction is a fibration
(`isSerreFibration_precompStar_i`); the cylinder retraction identifies the weak-equivalence test
with `d_{s,n}^*` (`isCubicalWeakEquivalence_i_iff_degreeMap`), which in loop coordinates is
`Serre.ptPre (pinchFold n s)` (`isCubicalWeakEquivalence_degreeMap_iff_ptPre`) and multiplies
`π_n Z` and `π_{n+r} Z` by `s` at every component.
-/

open Topology Set StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u x

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

section Fixed

variable (s : ℤ) (n : ℕ) [NeZero n] {Z : Type x} [TopologicalSpace Z] (z₀ : Z)

/-- For fixed `s` and `n`: `Z` has the RLP against `j_{s,n,k}` for every `k ≥ 0` iff
precomposition with the degree map is a cubical weak equivalence of `Map_*(S^n, Z)`. -/
theorem forall_hasExtensions_jMap_iff :
    (∀ k, HasExtensions (SphereDegree.jMap.{u} s n k) (SphereDegree.jSourceBase.{u} s n k) z₀) ↔
      IsCubicalWeakEquivalence (ptPre.{u} n z₀ (pinchFold n s)) := by
  rw [← isCubicalWeakEquivalence_degreeMap_iff_ptPre, ← isCubicalWeakEquivalence_i_iff_degreeMap]
  simp_rw [hasExtensions_jMap_iff]
  rw [hasRLPSet_cubeBoundary_iff]
  exact ⟨And.right, fun h => ⟨isSerreFibration_precompStar_i s n z₀, h⟩⟩

end Fixed

/-- The right lifting property of the pointed space `(Z, z₀)` against every member of `J`. -/
def HasRLPJ (S : Submonoid ℤ) {Z : Type x} [TopologicalSpace Z] (z₀ : Z) : Prop :=
  ∀ j : SphereDegree.JIdx S,
    HasExtensions (SphereDegree.J.{u} S j) (SphereDegree.JIdx.aBase.{u} j) z₀

/-- **Generator test.** For any pointed space `(Z, z₀)`,
the right lifting property against every member of `J` is equivalent to `Z` being `S`-local in
higher degrees (`g ↦ g ^ s` bijective on `π_n(Z, z₀)` for all `s ∈ S`, `n ≥ 2`). -/
theorem hasRLPJ_iff_isSLocalHigh (S : Submonoid ℤ) {Z : Type x} [TopologicalSpace Z] (z₀ : Z) :
    HasRLPJ.{u} S z₀ ↔ SphereDegree.IsSLocalHigh S z₀ := by
  constructor
  · intro h s hs m
    have hw := (forall_hasExtensions_jMap_iff.{u} s (m + 2) z₀).1 fun k =>
      h ⟨⟨s, hs⟩, m + 2, by omega, k⟩
    exact bijective_zpow_of_isCubicalWeakEquivalence_ptPre s (m + 2) z₀ hw
  · intro h j
    have hl := (SphereDegree.isSLocalHigh_iff S z₀).1 h (j.s : ℤ) j.s.2
    have hw := isCubicalWeakEquivalence_ptPre_of_bijective.{u} (j.s : ℤ) j.n z₀ j.two_le
      fun m _ hm => hl m (le_trans j.two_le hm)
    exact (forall_hasExtensions_jMap_iff.{u} (j.s : ℤ) j.n z₀).2 hw j.k

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
