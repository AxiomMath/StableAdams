module

public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.HopfClass.InfiniteOrder
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.AlgebraicTopology.KTheory.LineBundle.Invertible
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The free part `ℤ ⊕ ℤ·bott ⊆ K⁰(ℂP¹)`; the Hopf line as a unit

* **`cp1Hom : ℤ × ℤ →+ KZeroS (ℂP¹)`**, `(a, b) ↦ a + b·bott`, and **`cp1Hom_injective`** (rank at a point detects
  `a`, `bott_zsmul_eq_zero_iff` detects `b`);
* `hopfUnit`, the Hopf line as a unit of `VectS (ℂP¹)` (`hopfUnit_val`).
-/

noncomputable section

open StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

open Hopf

/-- `(a, b) ↦ a + b·bott`. -/
def cp1Hom : ℤ × ℤ →+ KZeroS (Grass 1 2) :=
  (zmultiplesHom _ (1 : KZeroS (Grass 1 2))).comp (AddMonoidHom.fst ℤ ℤ) +
    (zmultiplesHom _ bott).comp (AddMonoidHom.snd ℤ ℤ)

theorem cp1Hom_apply (a b : ℤ) : cp1Hom (a, b) = a • (1 : KZeroS (Grass 1 2)) + b • bott := by
  simp [cp1Hom]

theorem rankKS_one_pt (x : Grass 1 2) : rankKS (1 : KZeroS (Grass 1 2)) x = 1 := by
  change rankKS (Algebra.GrothendieckAddGroup.of vlineS) x = 1
  rw [rankKS_of]; rfl

/-- A base point of `ℂP¹`. -/
def cp1Pt : Grass 1 2 := ⟨phiM ![1, 0], phi_mem (fun h => by simpa using congrFun h 0)⟩

/-- **`ℤ ⊕ ℤ·bott` is free in `K⁰(ℂP¹)`.** -/
theorem cp1Hom_injective : Function.Injective cp1Hom := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ h
  rw [cp1Hom_apply] at h
  have hr := congrFun (congrArg rankKS h) cp1Pt
  simp only [map_add, map_zsmul, rankKS_bott, map_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, rankKS_one_pt,
    smul_zero, add_zero, smul_eq_mul, mul_one] at hr
  subst hr
  rw [zero_smul, zero_add, bott_zsmul_eq_zero_iff] at h
  rw [h]; rfl

/-! ### The Hopf line as a unit -/

/-- The Hopf line as a unit. -/
def hopfUnit : (VectS (Grass 1 2))ˣ :=
  Units.mkOfMulEqOne _ (Classical.choose (exists_inv_line isLine_hopf))
    (Classical.choose_spec (exists_inv_line isLine_hopf)).2

theorem hopfUnit_val : (hopfUnit : VectS (Grass 1 2)) = ⟦hopfLine⟧ := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
