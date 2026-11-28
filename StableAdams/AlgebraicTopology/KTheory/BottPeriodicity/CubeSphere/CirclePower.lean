module

public import StableAdams.Topology.Homotopy.HomotopyGroup.SphereRotation
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Sphere.SmashPower
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Order.CompletePartialOrder
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cube sphere `Iⁿ⁺¹/∂` is the realized circle power

Using the circle-power machinery:

* **`csphPow n : CSph (n+1) ≃ₜ powObj circle (Fin (n+1))`**, the descent of `SphereRot.cubeQ` along
  `Stable.qS`: both are quotient maps of the cube with the same relation (`cubeQ_eq_iff`, `cubeQ_surjective`,
  `isQuotientMap_cubeQ`); **`csphPow_qS`**: `csphPow (qS y) = cubeQ y` (the prescribed cube formula);
* **`csphReal n : CSph (n+1) ≃ₜ |circlePow (n+1)|`** (with `RealizedSmashPower.sphereLevelHomeo`),
  `csphReal_qS`;
* `ucg_I_csph`: `I × CSph (n+1)` is compactly generated (`I` locally compact, `qS` a quotient map; Mathlib
  `IsQuotientMap.continuous_lift_prod_right`).
-/

noncomputable section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom
open scoped unitInterval Topology Topology.Homotopy
open StableAdams.ConnectiveComplexKTheory.SymStab.SphereRot

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-- The cube sphere as a function on the cube. -/
theorem cubeQ_rel (n : ℕ) (a b : I^(Fin n)) (h : (bdRel n) a b) : cubeQ a = cubeQ b :=
  (cubeQ_eq_iff a b).2 h

/-- **The cube sphere is the circle power.** -/
def csphPow (n : ℕ) : CSph (n + 1) ≃ₜ StableAdams.SectionedFibrationClassification.TopSp.powObj Cir (Fin (n + 1)) where
  toFun := Quotient.lift (fun a => cubeQ a) (cubeQ_rel (n + 1))
  invFun z := qS (n + 1) (Function.surjInv cubeQ_surjective z)
  left_inv z := by
    induction z using Quotient.inductionOn with
    | h a =>
      change qS (n + 1) (Function.surjInv cubeQ_surjective (cubeQ a)) = qS (n + 1) a
      exact Quotient.sound ((cubeQ_eq_iff _ _).1 (Function.surjInv_eq cubeQ_surjective (cubeQ a)))
  right_inv z := Function.surjInv_eq cubeQ_surjective z
  continuous_toFun := continuous_quot_lift _ continuous_cubeQ
  continuous_invFun := by
    refine (isQuotientMap_cubeQ (ι := Fin (n + 1))).continuous_iff.2 ?_
    refine (qS (n + 1)).continuous.congr fun a => ?_
    exact (Quotient.sound ((cubeQ_eq_iff _ _).1 (Function.surjInv_eq cubeQ_surjective (cubeQ a)))).symm

theorem csphPow_qS (n : ℕ) (y : I^(Fin (n + 1))) : csphPow n (qS (n + 1) y) = cubeQ y := rfl

/-- **The cube sphere is the realized circle power.** -/
def csphReal (n : ℕ) : CSph (n + 1) ≃ₜ SSet.toTop.obj (PtSSet.toSSet.obj (StableAdams.SectionedFibrationClassification.RealizedSmashPower.circlePow.{0} (n + 1))) :=
  (csphPow n).trans (StableAdams.SectionedFibrationClassification.RealizedSmashPower.sphereLevelHomeo.{0} (n + 1)).symm

theorem csphReal_qS (n : ℕ) (y : I^(Fin (n + 1))) :
    csphReal n (qS (n + 1) y) = (StableAdams.SectionedFibrationClassification.RealizedSmashPower.sphereLevelHomeo.{0} (n + 1)).symm (cubeQ y) := rfl

/-- `I × Iⁿ⁺¹/∂` is compactly generated. -/
instance ucg_I_csph (n : ℕ) : UCompactlyGeneratedSpace.{0} (I × CSph n) := by
  refine uCompactlyGeneratedSpace_of_continuous_maps fun {Y} _ f hf => ?_
  refine (isQuotientMap_qS n).continuous_lift_prod_right (g := f) ?_
  have h := hf (CompHaus.of (I × I^(Fin n)))
    ⟨fun p => (p.1, qS n p.2), continuous_fst.prodMk ((qS n).continuous.comp continuous_snd)⟩
  exact h

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
