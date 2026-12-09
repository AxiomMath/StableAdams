module

public import StableAdams.Topology.Sphere.CubeQuotient.CP1
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.BaseSliceNormalization
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.Picard
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The square `I × I → ℂP¹` from the native cube orientation

* **`P0_eq_cp1Pt`**: the base point `P₀ = diag(1, 0)` is `cp1Pt`;
* `sqC : I × I → ℂP¹`, through `StableAdams.CubeQuotientSphere.cubeGrassHomeomorph : CSph 2 ≃ₜ ℂP¹` (the cube orientation
  of the native Bott step), with `sqC_bd`: the boundary of the square goes to `P₀`;
* **`edge_nat_or`**: for the edge coordinates of the simplicial circle, `ε_{θ* c} = ε_c ∘ θ_*` unless the
  first is `1` and the second `0` (from the proof pattern of
  `LoopComparison.loop_edgeCoord_naturality`).
-/

noncomputable section

open CategoryTheory Matrix Set Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ClassicalAdams

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-! ### The base point -/

theorem AA1_00 : appRow (appCol (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 = 1 := by
  change appRow (appCol (1 : Matrix (Fin 1) (Fin 1) ℂ)) (Fin.castSucc 0) (Fin.castSucc 0) = 1
  rw [appRow_castSucc, appCol_castSucc]
  rfl

theorem AA1_01 : appRow (appCol (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 1 = 0 := by
  change appRow (appCol (1 : Matrix (Fin 1) (Fin 1) ℂ)) (Fin.castSucc 0) (Fin.last 1) = 0
  rw [appRow_castSucc, appCol_last]

theorem AA1_1j (j : Fin 2) : appRow (appCol (1 : Matrix (Fin 1) (Fin 1) ℂ)) 1 j = 0 := by
  change appRow (appCol (1 : Matrix (Fin 1) (Fin 1) ℂ)) (Fin.last 1) j = 0
  exact appRow_last _ _

theorem P0_eq_cp1Pt : P0 = cp1Pt := by
  have hu : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0
  have hfix : P0.1 *ᵥ (![1, 0] : Fin 2 → ℂ) = ![1, 0] := by
    change appRow (appCol (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ (![1, 0] : Fin 2 → ℂ) = ![1, 0]
    ext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two, AA1_00, AA1_01]
    · simp [mulVec, dotProduct, AA1_1j]
  exact Subtype.ext (CP1.phiM_eq_of_fix P0 hu hfix).symm

/-! ### The square map -/

/-- The degree-one square `I × I → ℂP¹` (boundary to the base point). -/
def sqC : C(unitInterval × unitInterval, Grass 1 2) :=
  ⟨fun p => StableAdams.CubeQuotientSphere.cubeGrassHomeomorph (qS 2 ![p.1, p.2]),
    StableAdams.CubeQuotientSphere.cubeGrassHomeomorph.continuous.comp ((qS 2).continuous.comp
      (continuous_pi (Fin.forall_fin_two.2 ⟨continuous_fst, continuous_snd⟩)))⟩

theorem sqC_bd (p : unitInterval × unitInterval) (hp : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) : sqC p = P0 := by
  rw [P0_eq_cp1Pt]
  apply StableAdams.CubeQuotientSphere.cubeGrassHomeomorph_boundary
  rcases hp with h | h | h | h
  · exact ⟨0, Or.inl h⟩
  · exact ⟨0, Or.inr h⟩
  · exact ⟨1, Or.inl h⟩
  · exact ⟨1, Or.inr h⟩

/-! ### Edge coordinates of the simplicial circle -/

theorem edge_nat_or {k l : ℕ} (θ : Fin (l + 1) →o Fin (k + 1)) (c : Fin (k + 1)) (t : stdSimplex ℝ (Fin (l + 1))) :
    LoopComparison.edgeCoord (Circle.act θ c) t = LoopComparison.edgeCoord c (stdSimplex.map θ t) ∨
      (LoopComparison.edgeCoord (Circle.act θ c) t = 1 ∧ LoopComparison.edgeCoord c (stdSimplex.map θ t) = 0) := by
  by_cases h : ∃ s, ((Circle.uncut c).comp θ) s ≠ 0
  · left
    have e := Circle.uncut_act ((Circle.uncut c).comp θ) h
    rw [Circle.act_comp_uncut] at e
    change stdSimplexHomeomorphUnitInterval (stdSimplex.map (Circle.uncut (Circle.act θ c)) t) =
      stdSimplexHomeomorphUnitInterval (stdSimplex.map (Circle.uncut c) (stdSimplex.map θ t))
    rw [e, stdSimplex.map_comp_apply]
    rfl
  · right
    push Not at h
    have h0 : Circle.act θ c = 0 := by
      rw [← Circle.act_comp_uncut]
      exact Circle.act_eq_zero_of_forall h
    refine ⟨by rw [h0, LoopComparison.edgeCoord_zero], ?_⟩
    change stdSimplexHomeomorphUnitInterval (stdSimplex.map (Circle.uncut c) (stdSimplex.map θ t)) = 0
    rw [stdSimplex.map_comp_apply,
      LoopComparison.map_eq_vertex_of_forall (f := ⇑(Circle.uncut c) ∘ ⇑θ) (y := 0) h]
    rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
