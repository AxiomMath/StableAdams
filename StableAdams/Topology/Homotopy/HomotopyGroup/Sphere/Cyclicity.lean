module

public import StableAdams.Geometry.Manifold.PontryaginThom.SingletonFiber
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section



noncomputable section

open scoped Topology unitInterval RealInnerProductSpace
open Metric Set Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

/-- A finite ordered product, each of whose factors is `g` or `g⁻¹`, is an
integer power of `g`. -/
theorem exists_zpow_eq_list_prod_of_eq_or_eq_inv
    {G : Type*} [Group G] (g : G) (l : List G)
    (hl : ∀ a ∈ l, a = g ∨ a = g⁻¹) :
    ∃ z : ℤ, g ^ z = l.prod := by
  induction l with
  | nil =>
      exact ⟨0, by simp⟩
  | cons a l ih =>
      have ha : a = g ∨ a = g⁻¹ := hl a (by simp)
      have htail : ∀ b ∈ l, b = g ∨ b = g⁻¹ := by
        intro b hb
        exact hl b (by simp [hb])
      obtain ⟨z, hz⟩ := ih htail
      rcases ha with rfl | rfl
      · refine ⟨1 + z, ?_⟩
        rw [zpow_add, zpow_one, hz, List.prod_cons]
      · refine ⟨-1 + z, ?_⟩
        rw [zpow_add, zpow_neg_one, hz, List.prod_cons]

/-- The signed singleton local-normal-form principle makes the explicit
diagonal generator surjective on integer powers. -/
theorem diagonalGenerator_zpow_surjective_of_principle
    {d : ℕ} (hd : 0 < d)
    (H : SmoothRegularLoop.SingletonLocalNormalFormPrinciple d) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    Function.Surjective
      (fun z : ℤ => (diagonalGeneratorClass d) ^ z) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  intro z
  obtain ⟨B⟩ := exists_diagonalBridgeData hd z
  let P : SmoothRegularLoop d := B.northThomSmoothRegularLoop hd
  obtain ⟨factors, hone, hprod⟩ := P.smooth_regular_fiber_decomposition
  have hfactor : ∀ Q ∈ factors,
      homotopyClassOfGenLoop Q.loop = diagonalGeneratorClass d ∨
        homotopyClassOfGenLoop Q.loop = (diagonalGeneratorClass d)⁻¹ := by
    intro Q hQ
    exact Q.class_eq_generator_or_inv_of_local_normal_form hd
      (hone Q hQ) (H hd Q (hone Q hQ))
  obtain ⟨k, hk⟩ := exists_zpow_eq_list_prod_of_eq_or_eq_inv
    (diagonalGeneratorClass d)
    (factors.map fun Q => homotopyClassOfGenLoop Q.loop) (by
      intro a ha
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp ha
      exact hfactor Q hQ)
  have hP : homotopyClassOfGenLoop P.loop =
      (⟦B.northThomLoop⟧ : DiagonalSpherePi d) := by
    change (⟦P.loop⟧ : DiagonalSpherePi d) = ⟦B.northThomLoop⟧
    rw [show P.loop = B.northThomLoop by
      exact B.northThomSmoothRegularLoop_loop hd]
  refine ⟨k, ?_⟩
  exact hk.trans (hprod.symm.trans (hP.trans B.northThomLoop_class_eq))

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
