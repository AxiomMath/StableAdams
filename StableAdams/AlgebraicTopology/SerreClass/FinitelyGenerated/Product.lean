module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.GroupTheory.Finiteness
public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.Topology.Homotopy.Connectivity.SimplyConnectedSerreBase
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SerreSpectralSequence
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SingularHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite integral homology: Serre fibrations and products

Integral coefficients `ULift.{u} ℤ`, the actual `StableAdams.ArithmeticFractureSquare.SerreSS.singH`, spaces in `Type u`.

* `fg_total_of_serre`: a Serre fibration over a simply connected base with finitely generated base
  and fibre homology has finitely generated total homology (the supplied `fg_total`, with the Kan
  fibration `Sing p` from `isKanFibration_toSSet_map`);
* **`fg_prod`**: finite generation for `X × Y` (`Y` simply connected) from that of `X` and `Y`.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare.SerreSS HomotopicalAlgebra SSet.modelCategoryQuillen

universe u

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

instance fact_fg_uliftZ : Fact (AddGroup.FG (ULift.{u} ℤ)) :=
  ⟨AddGroup.fg_of_surjective (f := (AddEquiv.ulift.symm : ℤ ≃+ ULift.{u} ℤ).toAddMonoidHom)
    AddEquiv.ulift.symm.surjective⟩

/-- **Total finite generation over a simply connected base.** -/
theorem fg_total_of_serre {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B))
    (hp : StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration p) [PathConnectedSpace B] [SimplyConnectedSpace B] (b₀ : B)
    (hB : ∀ a, AddGroup.FG (singH (ULift.{u} ℤ) (TopCat.of B) a))
    (hF : ∀ b, AddGroup.FG (singH (ULift.{u} ℤ) (TopCat.of (p ⁻¹' {b₀})) b)) (n : ℕ) :
    AddGroup.FG (singH (ULift.{u} ℤ) (TopCat.of E) n) := by
  let q : TopCat.of E ⟶ TopCat.of B := TopCat.ofHom p
  have : Fibration (TopCat.toSSet.map q) :=
    StableAdams.ArithmeticFractureSquare.SerreSingularTransport.isKanFibration_toSSet_map q hp
  have : PathConnectedSpace (TopCat.of B) := ‹_›
  have : SimplyConnectedSpace (TopCat.of B) := ‹_›
  exact StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fg_total (ULift.{u} ℤ) q (b₀ : TopCat.of B) n
    (fun a _ => hB a) (fun b _ => hF b)

/-- **Finite generation for products.** -/
theorem fg_prod {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace Y]
    [SimplyConnectedSpace Y] (hX : ∀ a, AddGroup.FG (singH (ULift.{u} ℤ) (TopCat.of X) a))
    (hY : ∀ a, AddGroup.FG (singH (ULift.{u} ℤ) (TopCat.of Y) a)) (n : ℕ) :
    AddGroup.FG (singH (ULift.{u} ℤ) (TopCat.of (X × Y)) n) := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  refine fg_total_of_serre (E := X × Y) (B := Y) ContinuousMap.snd (isSerreFibration_snd (X := X) (Y := Y))
    y₀ hY (fun b => ?_) n
  have e : (ContinuousMap.snd : C(X × Y, Y)) ⁻¹' {y₀} ≃ₜ X := fiberSndHomeo (X := X) y₀
  exact (StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fg_singH_iff_of_iso (ULift.{u} ℤ)
    (TopCat.isoOfHomeo e) b).2 (hX b)

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
