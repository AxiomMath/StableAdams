module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.BasedClassSurjective
public import StableAdams.AlgebraicTopology.KTheory.Connective.HomotopyGroup.TelescopeComparison
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.Telescope.PiOne
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `π_{n+1}(T, b)` is the set of telescope classes of rank `vrank b` on the cube sphere, unconditionally

* `tel_smul_trivial`: `π₁(T, b)` acts trivially on `π_N(T, b)` (`subsingleton_fundamentalGroup_Tel`: the
  fundamental group of the telescope is trivial at every base point);
* **`telCubeEquiv n b : π_{n+1}(T, b) ≃ rankCls n b`**: `cubeToTClsEquiv` with its hypothesis discharged;
* **`kuCubeEquiv n : π_{n+2}(kuGeom) ≃ rankCls (n+1) (telPt frBase)`** (with `kuPiTel`).
-/

noncomputable section

open CategoryTheory Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
open scoped unitInterval Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-- **`π₁(T, b)` acts trivially on `π_N(T, b)`.** -/
theorem tel_smul_trivial (b : Tel) {N : Type*} [Fintype N] (g : FundamentalGroup Tel b)
    (a : HomotopyGroup N Tel b) : g • a = a := by
  have := subsingleton_fundamentalGroup_Tel b
  rw [Subsingleton.elim g 1, one_smul]

/-- **`π_{n+1}(T, b) ≃` telescope classes of rank `vrank b` on `Iⁿ⁺¹/∂`.** -/
def telCubeEquiv (n : ℕ) (b : Tel) : HomotopyGroup (Fin (n + 1)) Tel b ≃ rankCls n b :=
  cubeToTClsEquiv n b (tel_smul_trivial b)

theorem telCubeEquiv_apply (n : ℕ) (b : Tel) (a : HomotopyGroup (Fin (n + 1)) Tel b) :
    (telCubeEquiv n b a).1 = cubeToTCls (n + 1) b a := rfl

/-- **`π_{n+2}(kuGeom) ≃` telescope classes of rank `vrank (telPt frBase)` on `Iⁿ⁺²/∂`.** -/
def kuCubeEquiv (n : ℕ) : kuGeom.stableHomotopyGroup ((n : ℤ) + 2) ≃ rankCls (n + 1) (telPt (show FrOb from frBase)) :=
  (kuPiTel n).toEquiv.trans (Additive.toMul.trans (telCubeEquiv (n + 1) _))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
