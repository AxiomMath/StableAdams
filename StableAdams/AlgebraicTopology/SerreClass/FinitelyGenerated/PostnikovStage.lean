module

public import StableAdams.AlgebraicTopology.Postnikov.StageFiber
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.EilenbergMacLane
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.EilenbergMacLaneDegreeOne
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SerreSpectralSequence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite Postnikov stages have finitely generated homology

For a pointed path-connected, simply connected, Hausdorff `Z` of pointed CW type, with the actual
finite Postnikov tower `StableAdams.ArithmeticFractureSquare.PostnikovTower.P hZ hab` (`hab` the commutativity of `π₁`),
if `π_{j+2}(Z, z₀)` is finitely generated for `j < m` then every `H_n(P_{m+1})` is finitely
generated (`fg_singH_P`).

Induction on the stage: `P₁ = K(π₁ Z)` is the homogeneous bar of a trivial group (`fg_singH_K`);
`p_{k+1} : P_{k+2} → P_{k+1}` is a Serre fibration (`isSerreFibration_proj`) over a simply connected
base whose actual fibre `Fib hZ hab k` is based-homotopy-equivalent to `K(π_{k+2} Z, k + 2)`
(`exists_basedHomotopyEquiv_K`, `fg_singH_KA`), so `fg_total` applies.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.PostnikovTower
  StableAdams.ArithmeticFractureSquare.PostnikovFibers StableAdams.ArithmeticFractureSquare.HigherEM HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped Topology Topology.Homotopy

universe u

namespace StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

variable (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [hΛ : Fact (AddGroup.FG Λ)]
  {Z : Type u} [TopologicalSpace Z] [PathConnectedSpace Z] [SimplyConnectedSpace Z] {z₀ : Z}
  (hZ : Telescope.HasPointedCWType Z z₀) (hab : ∀ a b : π_ 1 Z z₀, a * b = b * a)

theorem subsingleton_pi1 : Subsingleton (π_ 1 Z z₀) :=
  (HomotopyGroup.pi1EquivFundamentalGroup (X := Z) (x := z₀)).subsingleton

theorem pathConnected_P (m : ℕ) : PathConnectedSpace (P hZ hab m) := by
  refine pathConnectedSpace_of_subsingleton_pi0 (base hZ hab m) ?_
  have : Subsingleton (π_ 0 Z z₀) := HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
  exact (Equiv.ofBijective _ (bijective_map_unit hZ hab m 0 (Nat.zero_le _))).symm.subsingleton

theorem simplyConnected_P (m : ℕ) (hm : 1 ≤ m) : SimplyConnectedSpace (P hZ hab m) := by
  have := pathConnected_P hZ hab m
  have : Subsingleton (π_ 1 Z z₀) := subsingleton_pi1
  exact simplyConnected_of (base hZ hab m)
    (Equiv.ofBijective _ (bijective_map_unit hZ hab m 1 hm)).symm.subsingleton

include hΛ in
/-- **Finite Postnikov stages have finitely generated homology.** -/
theorem fg_singH_P (m : ℕ) (hπ : ∀ j < m, AddGroup.FG (Coef (z₀ := z₀) j)) :
    ∀ n, AddGroup.FG (singH Λ (P hZ hab (m + 1)) n) := by
  induction m with
  | zero =>
    intro n
    have : Subsingleton (π_ 1 Z z₀) := subsingleton_pi1
    have : Subsingleton (PiOneAb Z z₀ hab) := inferInstanceAs (Subsingleton (Additive (π_ 1 Z z₀)))
    have : AddGroup.FG (PiOneAb Z z₀ hab) := fg_of_subsingleton
    exact fg_singH_K Λ (PiOneAb Z z₀ hab) n
  | succ m ih =>
    intro n
    have hB := ih (fun j hj => hπ j (by omega))
    let p : P hZ hab (m + 2) ⟶ P hZ hab (m + 1) := TopCat.ofHom (proj hZ hab (m + 1))
    have : Fibration (TopCat.toSSet.map p) :=
      StableAdams.ArithmeticFractureSquare.SerreSingularTransport.isKanFibration_toSSet_map p (isSerreFibration_proj hZ hab m)
    have := pathConnected_P hZ hab (m + 1)
    have := simplyConnected_P hZ hab (m + 1) (by omega)
    obtain ⟨F, -, -, -, e, -⟩ := exists_basedHomotopyEquiv_K hZ hab m
    have : AddGroup.FG (Coef (z₀ := z₀) m) := hπ m (by omega)
    exact fg_total Λ p (base hZ hab (m + 1)) n (fun a _ => hB a)
      (fun b _ => (fg_singH_iff_of_based Λ e b).1 (fg_singH_KA Λ (Coef (z₀ := z₀) m) m b))

end StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
