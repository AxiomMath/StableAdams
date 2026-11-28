module

public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.TelescopeComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Based homotopy classes as telescope classes on the cube sphere `Iⁿ/∂Iⁿ`

* `bdRel`, `CSph n := Iⁿ/∂Iⁿ` (compact), `qS` and `isQuotientMap_qS`;
* `descendLoop`, `descendHomotopy`: a generalized loop and a homotopy rel `∂Iⁿ` descend to the cube sphere
  (Mathlib `IsQuotientMap.continuous_lift_prod_right`);
* **`cubeCls : π_n(Y, y) → [CSph n, Y]`** for any space, and **`cubeToTCls : π_n(T, b) → TCls (CSph n)`** into the
  actual telescope classes; **`tvrank_cubeToTCls`**: its image has constant virtual rank `vrank b` (`n ≥ 1`).

The comparison of `cubeToTCls` with the reduced classes (bijectivity) and the identification of `CSph 2` with
`ℂP¹ = Grass 1 2` (a based homeomorphism) are not proved here.
-/

noncomputable section

open CategoryTheory Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom
open scoped unitInterval Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-- Identify all boundary points of the cube. -/
def bdRel (n : ℕ) : Setoid (I^(Fin n)) where
  r a b := a = b ∨ (a ∈ Cube.boundary (Fin n) ∧ b ∈ Cube.boundary (Fin n))
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.elim (fun e => Or.inl e.symm) (fun h => Or.inr ⟨h.2, h.1⟩),
    fun h₁ h₂ => by
      rcases h₁ with rfl | ⟨_, hb⟩
      · exact h₂
      · rcases h₂ with rfl | ⟨_, hc⟩
        · exact Or.inr ⟨‹_›, hb⟩
        · exact Or.inr ⟨‹_›, hc⟩⟩

/-- The cube sphere `Iⁿ/∂Iⁿ`. -/
abbrev CSph (n : ℕ) : Type := Quotient (bdRel n)

/-- The quotient map. -/
def qS (n : ℕ) : C(I^(Fin n), CSph n) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

theorem isQuotientMap_qS (n : ℕ) : IsQuotientMap (qS n) := isQuotientMap_quotient_mk'

variable {Y : Type} [TopologicalSpace Y] {y : Y}

/-- A generalized loop descends to the cube sphere. -/
def descendLoop {n : ℕ} (p : Ω^ (Fin n) Y y) : C(CSph n, Y) :=
  ⟨Quotient.lift (fun a => p a) (fun a b h => by
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · rw [GenLoop.boundary p a ha, GenLoop.boundary p b hb]),
    continuous_quot_lift _ p.1.continuous⟩

theorem descendLoop_qS {n : ℕ} (p : Ω^ (Fin n) Y y) (a : I^(Fin n)) : descendLoop p (qS n a) = p a := rfl

/-- A homotopy rel boundary descends to a homotopy of the descended maps. -/
def descendHomotopy {n : ℕ} {p q : Ω^ (Fin n) Y y}
    (H : (p : C(I^(Fin n), Y)).HomotopyRel q (Cube.boundary (Fin n))) :
    (descendLoop p).Homotopy (descendLoop q) where
  toFun z := Quotient.lift (fun a => H (z.1, a)) (fun a b h => by
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · change H (z.1, a) = H (z.1, b)
        rw [H.eq_fst z.1 ha, H.eq_fst z.1 hb]
        exact (GenLoop.boundary p a ha).trans (GenLoop.boundary p b hb).symm) z.2
  continuous_toFun := (isQuotientMap_qS n).continuous_lift_prod_right (f := qS n) (by
    exact H.continuous)
  map_zero_left z := by
    induction z using Quotient.inductionOn with | h a => exact H.apply_zero a
  map_one_left z := by
    induction z using Quotient.inductionOn with | h a => exact H.apply_one a

/-- **Based classes to free classes on the cube sphere.** -/
def cubeCls (n : ℕ) : HomotopyGroup (Fin n) Y y → Quotient (⟨ContinuousMap.Homotopic,
    ContinuousMap.Homotopic.equivalence⟩ : Setoid C(CSph n, Y)) :=
  Quotient.map (fun p => descendLoop p) fun _ _ h => by
    obtain ⟨H⟩ := h
    exact ⟨descendHomotopy H⟩

/-- **`π_n(T, b) → TCls (Iⁿ/∂Iⁿ)`.** -/
def cubeToTCls (n : ℕ) (b : Tel) : HomotopyGroup (Fin n) Tel b → TCls (CSph n) := cubeCls n

theorem cubeToTCls_mk (n : ℕ) (b : Tel) (p : Ω^ (Fin n) Tel b) :
    cubeToTCls n b ⟦p⟧ = ⟦descendLoop p⟧ := rfl

/-- **The image has constant virtual rank `vrank b`.** -/
theorem tvrank_cubeToTCls (n : ℕ) (b : Tel) (a : HomotopyGroup (Fin (n + 1)) Tel b) :
    tvrank (cubeToTCls (n + 1) b a) = fun _ => vrank b := by
  induction a using Quotient.inductionOn with | h p => ?_
  funext z
  induction z using Quotient.inductionOn with | h c => ?_
  change vrank (p c) = vrank b
  have hc : Continuous fun c : I^(Fin (n + 1)) => vrank (p c) := continuous_vrank.comp p.1.continuous
  let c0 : I^(Fin (n + 1)) := fun _ => 0
  have h0 : c0 ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  rw [PreconnectedSpace.constant inferInstance hc (x := c) (y := c0), GenLoop.boundary p c0 h0]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
