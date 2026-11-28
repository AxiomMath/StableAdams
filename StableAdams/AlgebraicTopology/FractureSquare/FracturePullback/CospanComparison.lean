module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.Comparison
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.BasepointIndependence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base-point independence of Mayer–Vietoris surjectivity

`MVSurj.of_basepoint`: Mayer–Vietoris surjectivity of a cospan with path-connected legs over a
simply connected base does not depend on the base point.
-/

open CategoryTheory Simplicial
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.Serre StableAdams.GammaSpaceHomotopyTheory SSet
  StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.CompactTest
open scoped Topology

noncomputable section

universe w v u

namespace StableAdams.ArithmeticFractureSquare.ModP

section Basepoint

variable {Y B C : Type*} [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace C]

/-- **Mayer–Vietoris surjectivity is independent of the base point** for path-connected legs over a
simply connected base. -/
theorem MVSurj.of_basepoint [PathConnectedSpace Y] [PathConnectedSpace C] [SimplyConnectedSpace B]
    {r : C(Y, B)} {l : C(C, B)} {y₀ y₁ : Y} {c₀ c₁ : C} {h₀ : r y₀ = l c₀} (h₁ : r y₁ = l c₁)
    {m : ℕ} (H : MVSurj r l y₀ c₀ h₀ m) : MVSurj r l y₁ c₁ h₁ m := by
  intro w
  let γY := (PathConnectedSpace.joined y₀ y₁).somePath
  let γC := (PathConnectedSpace.joined c₀ c₁).somePath
  let δ : Path (l c₀) (l c₁) := γC.map l.continuous
  obtain ⟨y, c, hw⟩ := H ((basepointChange δ (m + 2)).symm w)
  refine ⟨basepointChange γY (m + 2) y, basepointChange γC (m + 2) c, ?_⟩
  have e1 : basepointChange δ (m + 2) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r h₀ y) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r h₁ (basepointChange γY (m + 2) y) := by
    rw [← basepointChange_map' r h₀ h₁ γY (m + 2) y]
    exact congrFun (congrArg DFunLike.coe (basepointChange_indep δ _ (m + 2))) _
  have e2 : basepointChange δ (m + 2) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map l rfl c) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map l rfl (basepointChange γC (m + 2) c) :=
    basepointChange_map l γC (m + 2) c
  calc w = basepointChange δ (m + 2) ((basepointChange δ (m + 2)).symm w) :=
        ((basepointChange δ (m + 2)).apply_symm_apply w).symm
    _ = _ := by
        rw [hw, basepointChange_mul, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply,
          StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply, e1, e2]
        rfl

end Basepoint

variable {J : Type w} [Category.{v} J] (p : ℕ) [_root_.Fact p.Prime]

end StableAdams.ArithmeticFractureSquare.ModP
