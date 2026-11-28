module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.HomotopyGroupEquiv
public import StableAdams.GroupTheory.MonoidLocalization.GrothendieckRing
public import StableAdams.AlgebraicTopology.KTheory.LambdaRing.TensorSemiring
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.TelescopeEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `π_{n+2}(kuGeom)` as the reduced geometric `K⁰` of the cube sphere

* `vrank_telPt_frBase`: the telescope basepoint `telPt (0, ⟨0, V0⟩)` has virtual rank `0`;
* `rankKS_symm`: under `kzeroTelEquivS : KZeroS X ≃ TCls X`, the telescope virtual rank is the integral
  rank `rankKS` (`tvrank_telCmpKS`);
* `redK X := (rankKS : KZeroS X →+ (X → ℤ)).ker`, the classes of rank identically `0` (no rank localization);
* **`rankClsRedEquiv n`**: telescope classes of rank `0` on `Iⁿ⁺¹/∂` are `redK (CSph (n+1))`;
* **`kuRedEquiv n : π_{n+2}(kuGeom) ≃ redK (CSph (n+2))`** (with `kuCubeEquiv`).
-/

noncomputable section

open CategoryTheory Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

theorem vrank_telPt_frBase : vrank (telPt (show FrOb from frBase)) = 0 := rfl

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem rankKS_symm (c : TCls X) : rankKS (kzeroTelEquivS.symm c) = tvrank c := by
  conv_rhs => rw [← kzeroTelEquivS.apply_symm_apply c]
  exact (tvrank_telCmpKS _).symm

/-- The reduced classes: integral rank identically zero. -/
abbrev redK (X : Type) [TopologicalSpace X] [CompactSpace X] : AddSubgroup (KZeroS X) :=
  (rankKS : KZeroS X →+ (X → ℤ)).ker

/-- **Telescope classes of rank `0` are reduced `K⁰` classes.** -/
def rankClsRedEquiv (n : ℕ) {b : Tel} (hb : vrank b = 0) : rankCls n b ≃ redK (CSph (n + 1)) where
  toFun c := ⟨kzeroTelEquivS.symm c.1, by
    rw [AddMonoidHom.mem_ker, rankKS_symm, c.2, hb]; rfl⟩
  invFun y := ⟨kzeroTelEquivS y.1, by
    have h := y.2
    rw [AddMonoidHom.mem_ker] at h
    rw [hb, ← rankKS_symm, Equiv.symm_apply_apply, h]; rfl⟩
  left_inv c := Subtype.ext (kzeroTelEquivS.apply_symm_apply _)
  right_inv y := Subtype.ext (kzeroTelEquivS.symm_apply_apply _)

/-- **`π_{n+2}(kuGeom) ≃ K̃⁰(Iⁿ⁺²/∂)`.** -/
def kuRedEquiv (n : ℕ) : kuGeom.stableHomotopyGroup ((n : ℤ) + 2) ≃ redK (CSph (n + 2)) :=
  (kuCubeEquiv n).trans (rankClsRedEquiv (n + 1) vrank_telPt_frBase)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
