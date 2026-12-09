module

public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Basic
import StableAdams.AlgebraicTopology.KTheory.LambdaRing.CartanFormula
import StableAdams.AlgebraicTopology.KTheory.LambdaRing.ExteriorPowerOne
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Additivity of the classical Adams operations and their extension to virtual classes

* **`lamK_add`**: the λ-sequence of a sum is the Cauchy product (the Cartan law `lamS_add`);
* **`psiV_add`**, `psiV_zero_class`: `ψ^q` is additive on actual classes (Newton `psi_cauchy`);
* **`psiK q : KZeroS X →+ KZeroS X`**: the classical `q`-th Adams operation on all virtual
  classes, the extension of `psiVHom q`.
-/

noncomputable section

open StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- **The λ-sequence of a sum is the Cauchy product.** -/
theorem lamK_add (u v : VectS X) : lamK (u + v) = Newton.cauchy (lamK u) (lamK v) := by
  funext k
  rw [lamK, lamS_add, Newton.cauchy, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact KRing.of_mul _ _

/-- **The classical Adams operations are additive on actual classes.** -/
theorem psiV_add (q : ℕ) (u v : VectS X) : psiV q (u + v) = psiV q u + psiV q v := by
  rw [psiV, lamK_add, Newton.psi_cauchy _ _ (lamK_zero u) (lamK_zero v)]; rfl

theorem lamK_zero_class : lamK (0 : VectS X) = Newton.lineE 0 := by
  funext k
  rcases k with _ | k
  · exact lamK_zero 0
  · rw [lamK, lamS_eq_zero (k + 1) 0 fun x => by rw [map_zero]; exact Nat.succ_pos k, map_zero]
    rcases k with _ | k <;> rfl

theorem psiV_zero_class (q : ℕ) : psiV q (0 : VectS X) = 0 := by
  rw [psiV, lamK_zero_class]
  rcases q with _ | q
  · exact Newton.psi_zero _
  · rw [Newton.psi_line _ _ (Nat.succ_pos q), zero_pow (Nat.succ_ne_zero q)]

/-- `ψ^q` as an additive map on actual classes. -/
def psiVHom (q : ℕ) : VectS X →+ KZeroS X where
  toFun := psiV q
  map_zero' := psiV_zero_class q
  map_add' := psiV_add q

/-- **The classical `q`-th Adams operation on virtual classes.** -/
def psiK (q : ℕ) : KZeroS X →+ KZeroS X := Algebra.GrothendieckAddGroup.lift (psiVHom q)

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
