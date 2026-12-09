module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import StableAdams.Topology.Grassmannian.Infinite
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import StableAdams.Topology.Homotopy.HomotopyGroup.InducedMap
import StableAdams.AlgebraicTopology.KTheory.BU.FrameFibrationConnectingMap
import StableAdams.Topology.Grassmannian.InfiniteFiberOrbit
import StableAdams.Topology.Algebra.UnitaryGroup.HomotopyGroup.Pi1MulEquiv
import StableAdams.Topology.VectorBundle.Tautological.InfiniteDirectSum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `π₂(G∞(n)) ≅ ℤ` for `n ≥ 1`

* **`nonempty_pi2_Ginf_mulEquiv_int`**: `π₂(G∞(n), b) ≃* ℤ` at every point, for every `n ≥ 1`
  (connecting map of `q∞`, orbit trivialization, `π₁(U(n)) ≃* ℤ`);
* `h2_singularChains_eq`: the homology of `TauCeti.singularChains ℤ`, i.e. of Mathlib's singular
  chain complex with coefficients `ModuleCat.of ℤ ℤ`, is the homology `SSet.homology` of `Sing X`.
-/

noncomputable section

open CategoryTheory Function Topology StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- The singular chains compute the homology of `Sing X` used throughout `KGeom`. -/
theorem h2_singularChains_eq (X : Type) [TopologicalSpace X] (q : ℕ) :
    ((TauCeti.singularChains ℤ).obj (TopCat.of X)).homology q =
      (TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of ℤ ℤ) q := rfl

/-- **`π₂(G∞(n), b) ≃* ℤ` at every point, for `n ≥ 1`.** -/
theorem nonempty_pi2_Ginf_mulEquiv_int {n : ℕ} (hn : 1 ≤ n) (b : Ginf n) :
    Nonempty (HomotopyGroup (Fin 2) (Ginf n) b ≃* Multiplicative ℤ) := by
  obtain ⟨V, rfl⟩ := qInf_surjective (n := n) b
  obtain ⟨θ⟩ := nonempty_pi1_U_mulEquiv_int n hn
  let eB : HomotopyGroup (Fin 2) (Ginf n) (qInfC n V) ≃* HomotopyGroup (Fin 1) (fiber (qInfC n) (qInfC n V))
      (orbitHomeo V 1) :=
    MulEquiv.ofBijective (fibBoundaryHom isSerreFibration_qInf (orbitHomeo V 1) 0)
      (bijective_fibBoundary_qInf n 1 (orbitHomeo V 1))
  let eO := StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.homotopyGroupMulEquiv (N := Fin 1) (x := (1 : UG (Fin n))) (orbitHomeo V) rfl
  exact ⟨(eB.trans eO.symm).trans θ⟩

end StableAdams.ConnectiveComplexKTheory.KGeom
