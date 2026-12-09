module

public import StableAdams.Topology.Grassmannian.InfiniteLocalTriviality
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import StableAdams.Topology.Homotopy.Connectivity.SimplyConnectedSerreBase
import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.FrameActionToGrassmannian
import StableAdams.Topology.VectorBundle.Tautological.InfiniteDirectSum
import StableAdams.Topology.Algebra.UnitaryGroup.PathConnected
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The infinite Grassmannian `G∞(n)` is simply connected

* `exists_actInf_of_qInf_eq`: two frames with the same projection differ by a unitary;
* `joinedIn_fibre_qInf`: each fibre of `q∞` is path connected, since it is a `U(n)`-orbit and `U(n)` is path
  connected (`joined_one_unitary`);
* **`simplyConnectedSpace_Ginf`**: `G∞(n)` is simply connected. Simple connectivity descends from the contractible
  total space `F∞(n)` (`contractibleSpace_Finf`) along the Serre fibration `q∞` (`isSerreFibration_qInf`,
  `simplyConnected_base_of_serre`). This is the simple-connectivity input that a homology group completion needs
  before it can give a weak equivalence of the telescope components.
-/

noncomputable section

open Set Function Topology

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n : ℕ}

/-- Two infinite frames with the same projection differ by a unitary. -/
theorem exists_actInf_of_qInf_eq (V W : Finf n) (h : qInf V = qInf W) : ∃ u : UG (Fin n), actInf V u = W := by
  obtain ⟨u, hu⟩ := exists_transition (K := PUnit.{1}) (ContinuousMap.const _ V) (ContinuousMap.const _ W)
    (fun _ => h)
  exact ⟨u PUnit.unit, hu PUnit.unit⟩

/-- **The fibres of `q∞` are path connected.** -/
theorem joinedIn_fibre_qInf (V W : Finf n) (h : qInfC n V = qInfC n W) :
    JoinedIn (qInfC n ⁻¹' {qInfC n V}) V W := by
  obtain ⟨u, rfl⟩ := exists_actInf_of_qInf_eq V W h
  obtain ⟨γ⟩ := joined_one_unitary (ι := Fin n) u
  let δ : Path V (actInf V u) :=
    { toFun := fun t => actInf V (γ t)
      continuous_toFun := continuous_actInf.comp (continuous_const.prodMk γ.continuous)
      source' := by simp only [Path.source]; exact actInf_one V
      target' := by simp only [Path.target] }
  exact ⟨δ, fun t => by
    change qInf (actInf V (γ t)) = qInf V
    exact qInf_actInf V (γ t)⟩

/-- **`G∞(n)` is simply connected.** -/
instance simplyConnectedSpace_Ginf (n : ℕ) : SimplyConnectedSpace (Ginf n) := by
  have := contractibleSpace_Finf n
  exact SphereZigzagCoordinates.simplyConnected_base_of_serre (qInfC n) isSerreFibration_qInf qInf_surjective
    joinedIn_fibre_qInf

end StableAdams.ConnectiveComplexKTheory.KGeom
