module

public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.EilenbergSubcomplex
public import Mathlib.Algebra.Field.ULift
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.StableRange.MinimalKernel
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stable range for the algebra map of a simplicial `ℚ`-module

Let `G` be a simplicial module over the prime field `R` (`ℚ`, or `Qu = ULift ℚ` as used by the
`ℚ`-completion `ratCompletionFunctor`), and `a = (moduleAlgebra G).a : A_R (U G) ⟶ U G` the
algebra map `v ↦ Σ vₓ x` (here `aMap G`). The kernel `kerS G` of its linear form
`eps G : V (U G) ⟶ G` (`V` = augmentation ideal, `A_R (U G) ≅ U (V (U G))` by translation) is,
degreewise, the square `I²` of the augmentation ideal of the group algebra `R[G_n]`.

**Target ("stable range").** If `H_k(N G) = 0` for `k ≤ c`, then `a` is `(2c+2)`-connected
(`π_k` bijective for `k ≤ 2c+1`, surjective for all `k`, every vertex); equivalently
`H_k(N (kerS G)) = 0` for `k ≤ 2c+1`. This is `StableRangeStatement R c`.

Proved here (no hypotheses beyond those displayed):

* `isConnectedMap_a_iff` (any commutative ring): `a` is `n`-connected iff `H_k(kerS G) = 0` for
  `k < n`;
* **`algebra_map_connected_of_connected`** (prime field): if `H_k(N G) = 0` for `k ≤ c` then `a`
  is `(c+2)`-connected and `H_k(kerS G) = 0` for `k ≤ c + 1`;
* **`stableRange_of_minimal`**: the full target at `c` follows from the *minimal middle range*
  `MinimalMiddleRange R c`: for every `G` with `G_j = 0` for `j ≤ c`, `H_k(kerS G) = 0` for
  `c + 2 ≤ k ≤ 2c + 1`. (The transfer from connected to minimal `G`, through the Eilenberg
  subcomplex, is proved.)

Not proved here: `MinimalMiddleRange R c` for
`c ≥ 1` (classically: `I^n/I^{n+1} ≅ Symⁿ G` is `(n(c+1)-1)`-connected by Eilenberg–Zilber, plus
convergence of the `I`-adic filtration in the range, i.e. the rational homology of
Eilenberg–Mac Lane spaces below twice the connectivity).
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.BKRational

/-! ### The stable range -/

section Main

variable (R : Type u) [Field R]

/-- **The stable-range statement at connectivity `c`** (the target): for every simplicial
`R`-module `G` with `H_k(N G) = 0` for `k ≤ c`, the algebra map `a : A_R (U G) ⟶ U G` is a
`(2c+2)`-connected map of Kan complexes (at every vertex), and the kernel of its linear form has
vanishing Moore homology in degrees `≤ 2c+1`. -/
def StableRangeStatement (c : ℕ) : Prop :=
  ∀ G : SimplicialObject (ModuleCat.{u} R), (∀ k ≤ c, Subsingleton ((moore G).homology k)) →
    (letI := kanComplex_affine R (zeroV G); IsConnectedMap (2 * c + 2) (aMap G)) ∧
      ∀ k ≤ 2 * c + 1, Subsingleton ((moore (kerS G)).homology k)

/-- **The minimal middle range**: for every `G` with `G_j = 0` for `j ≤ c`, the kernel
has vanishing Moore homology in degrees `c + 2 ≤ k ≤ 2c + 1`. Empty for `c = 0`. -/
def MinimalMiddleRange (c : ℕ) : Prop :=
  ∀ G : SimplicialObject (ModuleCat.{u} R), (∀ j ≤ c, ∀ x : G _⦋j⦌, x = 0) →
    ∀ k, c + 2 ≤ k → k ≤ 2 * c + 1 → Subsingleton ((moore (kerS G)).homology k)

variable {R} (hR : ∀ c : R, ∃ q : ℚ, (q : R) = c)
include hR

/-- **Minimal case.** If `G_j = 0` for `j ≤ c`, then `eps G` is Moore-`(c+2)`-connected. -/
theorem isMooreConnected_eps_of_minimal {G : SimplicialObject (ModuleCat.{u} R)} {c : ℕ}
    (hmin : ∀ j ≤ c, ∀ x : G _⦋j⦌, x = 0) : IsMooreConnected (c + 2) (eps G) :=
  (isMooreConnected_eps_iff G (c + 2)).2 fun k hk =>
    subsingleton_kerS_homology_of_minimal hR hmin k (by omega)

/-- **Connected case, range `c + 1`.** If `H_k(N G) = 0` for `k ≤ c`, then `eps G` is
Moore-`(c+2)`-connected. -/
theorem isMooreConnected_eps_of_connected {G : SimplicialObject (ModuleCat.{u} R)} {c : ℕ}
    (hG : ∀ k ≤ c, Subsingleton ((moore G).homology k)) : IsMooreConnected (c + 2) (eps G) :=
  isMooreConnected_eps_of_quasiIso (eilι G c) (quasiIso_eilι hG) _
    (isMooreConnected_eps_of_minimal hR (fun _ hj x => eil_trivial G c hj x))

/-- **The algebra map of a `c`-connected simplicial module over the prime field is
`(c+2)`-connected**: `π_k(a)` is bijective for `k ≤ c + 1` and surjective for `k = c + 2` (all
vertices), and `H_k(N (kerS G)) = 0` for `k ≤ c + 1`. -/
theorem algebra_map_connected_of_connected {G : SimplicialObject (ModuleCat.{u} R)} {c : ℕ}
    (hG : ∀ k ≤ c, Subsingleton ((moore G).homology k)) :
    (letI := kanComplex_affine R (zeroV G); IsConnectedMap (c + 2) (aMap G)) ∧
      ∀ k ≤ c + 1, Subsingleton ((moore (kerS G)).homology k) := by
  have h := isMooreConnected_eps_of_connected hR hG
  have hK := (isMooreConnected_eps_iff G (c + 2)).1 h
  exact ⟨(isConnectedMap_a_iff G (c + 2)).2 hK, fun k hk => hK k (by omega)⟩

/-- **Reduction of the stable range to the minimal middle range.** -/
theorem stableRange_of_minimal {c : ℕ} (hM : MinimalMiddleRange R c) :
    StableRangeStatement R c := by
  intro G hG
  have hmin : ∀ j ≤ c, ∀ x : (eil G c) _⦋j⦌, x = 0 := fun _ hj x => eil_trivial G c hj x
  have hK' : ∀ k < 2 * c + 2, Subsingleton ((moore (kerS (eil G c))).homology k) := by
    intro k hk
    rcases Nat.lt_or_ge (c + 1) k with h | h
    · exact hM _ hmin k (by omega) (by omega)
    · exact subsingleton_kerS_homology_of_minimal hR hmin k h
  have h' := (isMooreConnected_eps_iff (eil G c) (2 * c + 2)).2 hK'
  have h := isMooreConnected_eps_of_quasiIso (eilι G c) (quasiIso_eilι hG) _ h'
  have hK := (isMooreConnected_eps_iff G (2 * c + 2)).1 h
  exact ⟨(isConnectedMap_a_iff G (2 * c + 2)).2 hK, fun k hk => hK k (by omega)⟩

end Main

/-! ### The rational instances -/

section Rational

lemma Qu_surj : ∀ c : Qu.{u}, ∃ q : ℚ, (q : Qu.{u}) = c := fun c => ⟨c.down, rfl⟩

end Rational

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange
