module

public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.StageLifting
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.TowerLifting
public import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.Relative
public import StableAdams.AlgebraicTopology.Completion.AffineResolution.Connectivity
public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.FirstCodegeneracy
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.Fibration
import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.Growth
import StableAdams.AlgebraicTopology.Completion.StableRange.Connectivity
import StableAdams.AlgebraicTopology.Completion.StableRange.ConnectivityNextDegree
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.LiftingConnectivity
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Convergence of the Tot tower of the rational affine resolution

Let `F` be a field of characteristic zero which is a quotient of `ℚ` (`ℚ` itself or
`Qu = ULift ℚ`), `(X, x₀)` a pointed simplicial set whose reduced `F`-homology vanishes in degrees
`≤ c` (`c ≥ 1`), and `Z = resolution (simplicialMonad F) X` (`Z^n = A_F^{n+1} X`), with its
linear structure `Lres X x₀`, its truncated totalizations `Tot_s Z` and `Tot Z = lim_s Tot_s Z`.

Main results (namespace `StableAdams.ArithmeticFractureSquare.BKCompleteness`):

* **`isConnectedMap_totSSucc`** (T2): `Tot_{s+1} Z ⟶ Tot_s Z` is `(c + s + 2)`-connected
  (`IsConnectedMap (c + s + 2)`: `π₀` bijective, `π_k` bijective at every vertex for
  `1 ≤ k < c + s + 2` and surjective for `k = c + s + 2`);
* **`isConnectedMap_totToTotS`** (T3): `Tot Z ⟶ Tot_s Z` is `(c + s + 2)`-connected;
* the `Qu` instances `isConnectedMap_totSSucc_Qu`, `isConnectedMap_totToTotS_Qu`;
* (T1) the relative mapping space `RelMap N s` (maps
  `Δ[r] ⊗ Δ[s+1] ⟶ U N` vanishing on `Δ[r] ⊗ ∂Δ[s+1]`) is Kan, and `π_k(RelMap N s, v)` is trivial
  at every vertex when `H_j(N) = 0` for all `j ≤ k + s + 1` (`subsingleton_π_relMap`).

The proofs go through lifting properties, which are strictly stable under the inverse limit, so
no `lim¹`/Milnor sequence is needed:

1. the fibre square of the Tot tower and the mapping-space adjunction reduce lifting
   `∂Δ[k] ⟶ Δ[k]` against `Tot_{s+1} Z ⟶ Tot_s Z` to lifting the pushout-product inclusion
   `(∂Δ[k] ⊗ Δ[s+1]) ∪ (Δ[k] ⊗ ∂Δ[s+1]) ⟶ Δ[k] ⊗ Δ[s+1]` against the matching map
   `Z^{s+1} ⟶ M^{s+1} Z`;
2. the matching map is a split linear surjection with kernel `N^{s+1} = normS (Lres X x₀) s`,
   so this is the extension of maps into `U N^{s+1}` along a monomorphism whose
   nondegenerate simplices have dimension `≤ k + s + 1`;
3. `U N → *` extends along `∂Δ[d] ⟶ Δ[d]` when `H_{d-1}(N) = 0`, and
   `H_j(N^{s+1}) = 0` for `j ≤ c + 2(s+1)` (`normalizedGrowth_all`); since `k + s ≤ c + 2s + 2`
   for `k ≤ c + s + 2`, the stage lifts against all `∂Δ[k]`, `k ≤ c + s + 2`;
4. lifting against `∂Δ[k]` for `k ≤ n` gives `n`-connectivity, and the stage
   lifts compose through the tower limit.
-/

universe u

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.BKCoefficient
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-! ### Linear cosimplicial simplicial sets -/

section Linear

variable {R : Type u} [Ring R] {Z : CosimplicialObject SSet.{u}}

/-- A linear cosimplicial simplicial set is Reedy fibrant (categorical form). -/
theorem reedyFib_of_linear (L : LinearStructure R Z) :
    StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy.reedyFib StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy.reedy SSet.{u}
      (terminal.from (Z : SimplexCategory ⥤ SSet.{u})) :=
  (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.reedyFibrant_iff_reedyFib Z).1 L.reedyFibrant

variable (L : LinearStructure R Z) (c : ℕ)
  (hN : ∀ t j, j ≤ c + 2 * (t + 1) → Subsingleton ((moore (normS L t)).homology j))
include hN

/-- The stage `Tot_{s+1} Z ⟶ Tot_s Z` lifts against `∂Δ[k]` for `k ≤ c + s + 2`. -/
theorem hasLiftingProperty_totSSucc_of_growth (s k : ℕ) (hk : k ≤ c + s + 2) :
    HasLiftingProperty (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ((totSSucc s).app Z) :=
  hasLiftingProperty_totSSucc_of_homology L s k fun j hj => hN s j (by omega)

/-- `Tot Z ⟶ Tot_s Z` lifts against `∂Δ[k]` for `k ≤ c + s + 2`. -/
theorem hasLiftingProperty_totToTotS_of_growth (s k : ℕ) (hk : k ≤ c + s + 2) :
    HasLiftingProperty (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ((totToTotS s).app Z) :=
  hasLiftingProperty_totToTotS_of_tower Z _ s fun j =>
    hasLiftingProperty_totSSucc_of_growth L c hN (s + j) k (by omega)

/-- **`Tot_{s+1} Z ⟶ Tot_s Z` is `(c + s + 2)`-connected** for a linear `Z` whose normalized
pieces satisfy the growth bound `H_j(N^{t+1}) = 0` for `j ≤ c + 2(t+1)`. -/
theorem isConnectedMap_totSSucc_of_linear (s : ℕ) :
    letI := totS_kanComplex (reedyFib_of_linear L) (s + 1)
    letI := totS_kanComplex (reedyFib_of_linear L) s
    IsConnectedMap (c + s + 2) ((totSSucc s).app Z) :=
  letI := totS_kanComplex (reedyFib_of_linear L) (s + 1)
  letI := totS_kanComplex (reedyFib_of_linear L) s
  isConnectedMap_of_hasLiftingProperty _ _ fun k hk =>
    hasLiftingProperty_totSSucc_of_growth L c hN s k hk

/-- **`Tot Z ⟶ Tot_s Z` is `(c + s + 2)`-connected** under the same growth bound. -/
theorem isConnectedMap_totToTotS_of_linear (s : ℕ) :
    letI := tot_kanComplex_of_reedyFib Z (reedyFib_of_linear L)
    letI := totS_kanComplex (reedyFib_of_linear L) s
    IsConnectedMap (c + s + 2) ((totToTotS s).app Z) :=
  letI := tot_kanComplex_of_reedyFib Z (reedyFib_of_linear L)
  letI := totS_kanComplex (reedyFib_of_linear L) s
  isConnectedMap_of_hasLiftingProperty _ _ fun k hk =>
    hasLiftingProperty_totToTotS_of_growth L c hN s k hk

end Linear

/-! ### The rational affine resolution -/

section Affine

variable {F : Type u} [Field F] [CharZero F] (hF : ∀ c : F, ∃ q : ℚ, (q : F) = c)
  (X : SSet.{u}) (x₀ : X _⦋0⦌) (c : ℕ) (hc : 1 ≤ c)
  (hX : ∀ k ≤ c, Subsingleton ((moore (V F X)).homology k))
include hF hc hX

/-- **(T2) The Tot-tower maps of the rational affine resolution are highly connected.** If the
reduced `F`-homology of `X` vanishes in degrees `≤ c` (`c ≥ 1`, `F` of characteristic zero with
`ℚ ↠ F`), then for `Z = resolution (simplicialMonad F) X` the map `Tot_{s+1} Z ⟶ Tot_s Z` is
`(c + s + 2)`-connected. -/
theorem isConnectedMap_totSSucc (s : ℕ) :
    letI := totS_kanComplex (reedyFib_of_linear (Lres (R := F) X x₀)) (s + 1)
    letI := totS_kanComplex (reedyFib_of_linear (Lres (R := F) X x₀)) s
    IsConnectedMap (c + s + 2) ((totSSucc s).app (resolution (simplicialMonad F) X)) :=
  isConnectedMap_totSSucc_of_linear (Lres (R := F) X x₀) c
    (normalizedGrowth_all hF X x₀ c hc hX) s

/-- **(T3) Convergence of the Tot tower of the rational affine resolution.** Under the same
hypotheses, `Tot Z ⟶ Tot_s Z` is `(c + s + 2)`-connected for every `s`. -/
theorem isConnectedMap_totToTotS (s : ℕ) :
    letI := tot_kanComplex_of_reedyFib (resolution (simplicialMonad F) X)
      (reedyFib_of_linear (Lres (R := F) X x₀))
    letI := totS_kanComplex (reedyFib_of_linear (Lres (R := F) X x₀)) s
    IsConnectedMap (c + s + 2) ((totToTotS s).app (resolution (simplicialMonad F) X)) :=
  isConnectedMap_totToTotS_of_linear (Lres (R := F) X x₀) c
    (normalizedGrowth_all hF X x₀ c hc hX) s

end Affine

/-! ### `Qu = ULift ℚ` -/

section Qu

variable (X : SSet.{u}) (x₀ : X _⦋0⦌) (c : ℕ) (hc : 1 ≤ c)
  (hX : ∀ k ≤ c, Subsingleton ((moore (V Qu.{u} X)).homology k))
include hc hX

/-- (T2) for `Qu = ULift ℚ` (the coefficients of `ratCompletionFunctor`). -/
theorem isConnectedMap_totSSucc_Qu (s : ℕ) :
    letI := totS_kanComplex (reedyFib_of_linear (Lres (R := Qu.{u}) X x₀)) (s + 1)
    letI := totS_kanComplex (reedyFib_of_linear (Lres (R := Qu.{u}) X x₀)) s
    IsConnectedMap (c + s + 2) ((totSSucc s).app (resolution (simplicialMonad Qu.{u}) X)) :=
  isConnectedMap_totSSucc Qu_surj X x₀ c hc hX s

/-- (T3) for `Qu = ULift ℚ`. -/
theorem isConnectedMap_totToTotS_Qu (s : ℕ) :
    letI := tot_kanComplex_of_reedyFib (resolution (simplicialMonad Qu.{u}) X)
      (reedyFib_of_linear (Lres (R := Qu.{u}) X x₀))
    letI := totS_kanComplex (reedyFib_of_linear (Lres (R := Qu.{u}) X x₀)) s
    IsConnectedMap (c + s + 2) ((totToTotS s).app (resolution (simplicialMonad Qu.{u}) X)) :=
  isConnectedMap_totToTotS Qu_surj X x₀ c hc hX s

end Qu

end StableAdams.ArithmeticFractureSquare.BKCompleteness
