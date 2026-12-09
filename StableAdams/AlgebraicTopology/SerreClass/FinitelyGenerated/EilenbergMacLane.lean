module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.PathFibration
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.EilenbergMacLaneDegreeOne
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SingularHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Eilenberg–Mac Lane models `K(A, m + 2)` have finitely generated homology

For a finitely generated abelian group `A : Type u` and `Λ` commutative Noetherian with finitely
generated additive group, every `singH Λ (HigherEM.KA A m) n` is finitely generated
(`fg_singH_KA`), for the models `KA A m = K(A, m + 2)`.

Route: the based path fibration
`P_* K → K` (`EMPathFibration.isSerreFibration_endpoint`, contractible total space) has fibre
`Ω K = Loops (kPt A m)`, path connected, based-homotopy-equivalent to `KLower A m`
(`exists_basedHomotopyEquiv_lower`): the homogeneous bar `K A` for `m = 0` (`fg_singH_K`, the actual
`K(A, 1)` base case) and `KA A (m - 1)` otherwise (induction). The base `K(A, m + 2)` is simply
connected, so `fg_base_of_contractible_total` applies.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.EMPathFibration
  StableAdams.ArithmeticFractureSquare.HigherEM HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped Topology.Homotopy

universe u

namespace StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

/-- A path-connected space with trivial `π₁` at one point is simply connected. -/
theorem simplyConnected_of {Z : Type u} [TopologicalSpace Z] [PathConnectedSpace Z] (z : Z)
    (h : Subsingleton (HomotopyGroup (Fin 1) Z z)) : SimplyConnectedSpace Z := by
  have hA : Subsingleton (FundamentalGroup Z z) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := Z) (x := z)).symm.subsingleton
  have hE : Subsingleton (FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk z) :=
    ⟨fun a b => congrArg End.asHom (hA.elim (.of a) (.of b))⟩
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun x γ => ?_⟩
  let d : FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk x :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z x)
  have h1 : d ≫ (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x) ≫
      inv d = 𝟙 (FundamentalGroupoid.mk z) := hE.elim _ _
  have h2 : @Eq (FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x)
      (Path.Homotopic.Quotient.mk γ) (𝟙 (FundamentalGroupoid.mk x)) := by
    rw [← cancel_epi d, ← cancel_mono (inv d)]
    simpa using h1
  exact Quotient.exact h2

/-- Based homotopy equivalences preserve finite generation of `singH`. -/
theorem fg_singH_iff_of_based (Λ : Type u) [CommRing Λ] {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] {a₀ : A} {b₀ : B} (e : StableAdams.ArithmeticFractureSquare.Telescope.BasedHomotopyEquiv A B a₀ b₀)
    (n : ℕ) : AddGroup.FG (singH Λ (TopCat.of A) n) ↔ AddGroup.FG (singH Λ (TopCat.of B) n) := by
  let h : ContinuousMap.HomotopyEquiv A B :=
    ⟨e.toFun, e.invFun, ⟨e.left.toHomotopy⟩, ⟨e.right.toHomotopy⟩⟩
  exact fg_singH_iff_of_kanW Λ (TopCat.ofHom e.toFun)
    (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv h) n

/-- The endpoint fibration `P_* Z → Z` in `TopCat`. -/
abbrev endpointTop {Z : Type u} [TopologicalSpace Z] (z₀ : Z) :
    TopCat.of (pathsFrom z₀) ⟶ TopCat.of Z :=
  TopCat.ofHom (endpoint z₀)

instance fibration_endpointTop {Z : Type u} [TopologicalSpace Z] (z₀ : Z) :
    Fibration (TopCat.toSSet.map (endpointTop z₀)) :=
  StableAdams.ArithmeticFractureSquare.SerreSingularTransport.isKanFibration_toSSet_map _ (isSerreFibration_endpoint z₀)

variable (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [hΛ : Fact (AddGroup.FG Λ)]

omit [IsNoetherianRing Λ] in
/-- The loop-space step on the models. -/
theorem fg_singH_KA_of_lower (A : Type u) [AddCommGroup A] (m : ℕ)
    (hL : ∀ q, AddGroup.FG (singH Λ (EMPathFibration.KLower A m) q)) (n : ℕ) :
    AddGroup.FG (singH Λ (KA A m) n) := by
  have : PathConnectedSpace (KA A m) := pathConnectedSpace_KA A m
  have : SimplyConnectedSpace (KA A m) :=
    simplyConnected_of (kPt A m) (subsingleton_homotopyGroup_KA_lt A m (by omega))
  have : PathConnectedSpace ((endpointTop (kPt A m)).hom ⁻¹' {kPt A m}) :=
    pathConnectedSpace_loopK A m
  obtain ⟨F, -, -, -, e, -⟩ := exists_basedHomotopyEquiv_lower A m
  exact fg_base_of_contractible_total Λ (endpointTop (kPt A m)) (kPt A m)
    (fun q => (fg_singH_iff_of_based Λ e q).1 (hL q)) n

/-- **`K(A, m + 2)` has finitely generated homology** (the actual models `HigherEM.KA A m`). -/
theorem fg_singH_KA (A : Type u) [AddCommGroup A] [AddGroup.FG A] :
    ∀ (m n : ℕ), AddGroup.FG (singH Λ (KA A m) n) := by
  intro m
  induction m with
  | zero => exact fg_singH_KA_of_lower Λ A 0 (fun q => fg_singH_K Λ A q)
  | succ m ih => exact fg_singH_KA_of_lower Λ A (m + 1) ih

end StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
