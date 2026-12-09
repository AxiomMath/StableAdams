module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Instances.Matrix
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.LinearAlgebra.Matrix.GeneralLinearGroup.Monomial
public import StableAdams.Topology.Homotopy.HomotopyGroup.Map
import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.InfiniteCyclic
import StableAdams.Topology.Algebra.UnitaryGroup.HomotopyGroup.Pi1
import StableAdams.Topology.Algebra.UnitaryGroup.HomotopyGroup.StableRange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `π₁(U(n)) ≃* ℤ`

* `pointMulEquiv`: equal base points give isomorphic homotopy groups;
* `mapMulEquiv`: a continuous based map that is bijective on `π_N` (`N` nonempty) induces a
  `MulEquiv`, through `StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom`;
* `nonempty_pi1_U1_mulEquiv_int`: `π₁(U(1), 1) ≃* ℤ`, through `U(1) ≃ₜ S¹` (`u1CircleHomeo`);
* **`nonempty_pi1_U_mulEquiv_int`**: `π₁(U(n), 1) ≃* ℤ` for every `n ≥ 1`, by induction on `n`
  along the stabilization `sU`, which is bijective on `π₁` (`bijective_pi_sU`).
-/

noncomputable section

open Set Function Topology StableAdams.ArithmeticFractureSquare.Serre Matrix

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- Equal base points give isomorphic homotopy groups. -/
def pointMulEquiv {N X : Type} [DecidableEq N] [Nonempty N] [TopologicalSpace X] {x y : X} (h : x = y) :
    HomotopyGroup N X x ≃* HomotopyGroup N X y := by
  subst h; exact MulEquiv.refl _

/-- A based map bijective on `π_N` induces a group isomorphism. -/
def mapMulEquiv {N X Y : Type} [DecidableEq N] [Nonempty N] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (hf : Bijective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap N f x)) :
    HomotopyGroup N X x ≃* HomotopyGroup N Y (f x) :=
  MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom f rfl) (by
    change Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (x := x) f rfl)
    rw [sffc_map_eq]; exact hf)

/-- **`π₁(U(1), 1) ≃* ℤ`.** -/
theorem nonempty_pi1_U1_mulEquiv_int : Nonempty (HomotopyGroup (Fin 1) (UG (Fin 1)) 1 ≃* Multiplicative ℤ) := by
  obtain ⟨θ⟩ := StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.pin_sphere_n_mulEquiv_int 0 (u1CircleHomeo 1)
  exact ⟨(StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.homotopyGroupMulEquiv u1CircleHomeo rfl).trans θ⟩

/-- **`π₁(U(n), 1) ≃* ℤ` for every `n ≥ 1`.** -/
theorem nonempty_pi1_U_mulEquiv_int : ∀ n : ℕ, 1 ≤ n →
    Nonempty (HomotopyGroup (Fin 1) (UG (Fin n)) 1 ≃* Multiplicative ℤ)
  | 0, h => absurd h (by norm_num)
  | 1, _ => nonempty_pi1_U1_mulEquiv_int
  | n + 2, _ => by
    obtain ⟨e⟩ := nonempty_pi1_U_mulEquiv_int (n + 1) (by omega)
    exact ⟨((pointMulEquiv (sUC_one (n + 1))).symm.trans
      (mapMulEquiv (sUC (n + 1)) 1 (bijective_pi_sU (n + 1) 1 (by omega) 1)).symm).trans e⟩

end StableAdams.ConnectiveComplexKTheory.KGeom
