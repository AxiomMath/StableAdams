module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicTopology.KTheory.BU.UnitaryStabilization
import Mathlib.Topology.Homotopy.Lifting
import StableAdams.AlgebraicTopology.KTheory.BU.FrameFibrationConnectingMap
import StableAdams.Topology.Algebra.UnitaryGroup.HomotopyGroup.Pi1
import StableAdams.Topology.Algebra.UnitaryGroup.HomotopyGroup.StableRange
import StableAdams.Topology.Algebra.UnitaryGroup.HomotopyGroup.Stability
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `π_{k+2}(U(1)) = 0`, and surjectivity of `sU` on homotopy groups

* **`isSerreFibration_of_isCoveringMap`**: a covering map is a Serre fibration, by Mathlib's homotopy lifting
  `IsCoveringMap.liftHomotopy`;
* `subsingleton_pi_discrete`: positive homotopy groups of a discrete space vanish;
* **`subsingleton_pi_circle`**: `π_{k+2}(S¹) = 0`. Apply `bijective_fibBoundary_of_contractible` to the covering
  `Circle.exp : ℝ → S¹` (Mathlib `Circle.isCoveringMap_exp`), whose total space is contractible and whose fibres are
  discrete;
* `circleUSphereHomeo : S¹ ≃ₜ S(ℂ¹)` and **`subsingleton_pi_U1`**: `π_{k+2}(U(1), u) = 0`;
* **`surjective_pi_sU`**: `sU : U(n) → U(n+1)` is surjective on `π_k` for `k < 2n + 1`.
-/

noncomputable section

open Set Function Topology StableAdams.ArithmeticFractureSquare.Serre Matrix Metric
open scoped unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- **A covering map is a Serre fibration.** -/
theorem isSerreFibration_of_isCoveringMap {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B))
    (cov : IsCoveringMap p) : IsSerreFibration p := by
  intro m g H h
  let H' : C(I × Cube m, B) := H.comp ⟨Prod.swap, continuous_swap⟩
  have h0 : ∀ a, H' (0, a) = p (g a) := fun a => h a
  refine ⟨(cov.liftHomotopy H' g h0).comp ⟨Prod.swap, continuous_swap⟩, fun x => cov.liftHomotopy_zero H' g h0 x,
    ?_⟩
  ext ⟨x, t⟩
  exact congrFun (cov.liftHomotopy_lifts H' g h0) (t, x)

/-- Positive homotopy groups of a discrete space vanish. -/
theorem subsingleton_pi_discrete {F : Type} [TopologicalSpace F] [DiscreteTopology F] (k : ℕ) (e : F) :
    Subsingleton (HomotopyGroup (Fin (k + 1)) F e) := by
  have hc : ∀ γ : GenLoop (Fin (k + 1)) F e, γ = GenLoop.const := fun γ => by
    let t0 : I^ Fin (k + 1) := fun _ => 0
    have ht0 : t0 ∈ Cube.boundary (Fin (k + 1)) := ⟨0, Or.inl rfl⟩
    refine GenLoop.ext _ _ fun t => ?_
    have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace (I^ Fin (k + 1))) γ.1.continuous
      (x := t) (y := t0)
    exact this.trans (GenLoop.boundary γ t0 ht0)
  exact ⟨fun a b => Quotient.inductionOn₂ a b fun γ δ => by rw [hc γ, hc δ]⟩

/-- **`π_{k+2}(S¹) = 0`.** -/
theorem subsingleton_pi_circle (k : ℕ) (z : Circle) : Subsingleton (HomotopyGroup (Fin (k + 2)) Circle z) := by
  have cov := Circle.isCoveringMap_exp
  obtain ⟨x, hx⟩ := Circle.exp_surjective z
  have hd : DiscreteTopology (fiber Circle.exp z) := (cov z).1
  have hb := bijective_fibBoundary_of_contractible Circle.exp (isSerreFibration_of_isCoveringMap _ cov)
    (⟨x, hx⟩ : fiber Circle.exp z) (k + 1)
  have := subsingleton_pi_discrete (F := fiber Circle.exp z) k ⟨x, hx⟩
  exact hb.injective.subsingleton

theorem hip_fin1 (w : Fin 1 → ℂ) : hip w w = ((‖w 0‖ ^ 2 : ℝ) : ℂ) := by
  rw [hip, dotProduct, Fin.sum_univ_one, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast; ring

/-- `S¹ ≃ₜ S(ℂ¹)`. -/
def circleUSphereHomeo : Circle ≃ₜ USphere (Fin 1) where
  toFun z := ⟨fun _ => (z : ℂ), by rw [hip_fin1, Circle.norm_coe]; norm_num⟩
  invFun y := ⟨y.1 0, mem_sphere_zero_iff_norm.2 (by
    have h := y.2
    rw [hip_fin1] at h
    have h2 : ‖y.1 0‖ ^ 2 = 1 := by exact_mod_cast h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2)⟩
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    funext i
    fin_cases i; rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (f := fun z : Circle => fun _ : Fin 1 => (z : ℂ)) ?_ _
    exact continuous_pi fun _ => continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (f := fun y : USphere (Fin 1) => y.1 0) ?_ _
    exact (continuous_apply (0 : Fin 1)).comp continuous_subtype_val

/-- **`π_{k+2}(U(1), u) = 0`.** -/
theorem subsingleton_pi_U1 (k : ℕ) (u : UG (Fin 1)) : Subsingleton (HomotopyGroup (Fin (k + 2)) (UG (Fin 1)) u) := by
  let e := u1SphereHomeo.trans circleUSphereHomeo.symm
  have := subsingleton_pi_circle k (e u)
  exact (bijective_pi_homeo (N := Fin (k + 2)) e u).injective.subsingleton

/-- **`sU` is surjective on `π_k` for `k < 2n + 1`.** -/
theorem surjective_pi_sU (n k : ℕ) (hk : k < 2 * n + 1) (u : UG (Fin n)) :
    Surjective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin k) (sUC n) u) := by
  have hs := surjective_pi_sphereStab_incl (0 : Fin (n + 1)) n (Fintype.card_fin _) hk
    (fibStabHomeo (0 : Fin (n + 1)) (stabHomeo (0 : Fin (n + 1)) (reHomeo (kap0 n) u)))
  rw [sffc_map_eq] at hs
  have hb := (bijective_pi_homeo (N := Fin k) (fibStabHomeo (0 : Fin (n + 1))) _).comp
    ((bijective_pi_homeo (N := Fin k) (stabHomeo (0 : Fin (n + 1))) _).comp
      (bijective_pi_homeo (N := Fin k) (reHomeo (kap0 n)) u))
  have he : ∀ {A B : C(UG (Fin n), UG (Fin (n + 1)))}, A = B →
      (Surjective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin k) A u) ↔ Surjective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin k) B u)) :=
    fun h => by subst h; rfl
  rw [he (sUC_eq_comp n), StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp, StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp,
    StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp]
  exact hs.comp hb.surjective

end StableAdams.ConnectiveComplexKTheory.KGeom
