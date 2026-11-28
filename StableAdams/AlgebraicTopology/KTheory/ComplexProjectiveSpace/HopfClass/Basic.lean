module

public import StableAdams.AlgebraicTopology.KTheory.LineBundle.IsLine
public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.HopfClass.GrassmannianPath
public import StableAdams.GroupTheory.MonoidLocalization.GrothendieckRing
import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.HopfClass.Relation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The reduced Hopf class on `ℂP¹ = S²`

With `hK = [H] ∈ KZeroS (G(1,2))` the class of the Hopf line and `bott = hK - 1` the reduced Hopf (Bott) class:

* **`bott_sq`**: `(H - 1)² = 0` (the Hopf relation `hopf_relation`);
* `rankKS_bott`: the reduced class has virtual rank `0`.
-/

noncomputable section

open StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Hopf

/-- The class of the Hopf line. -/
def hK : KZeroS (Grass 1 2) := Algebra.GrothendieckAddGroup.of (⟦hopfLine⟧ : VectS (Grass 1 2))

/-- **The reduced Hopf (Bott) class** `H - 1`. -/
def bott : KZeroS (Grass 1 2) := hK - 1

theorem isLine_hopf : IsLine (⟦hopfLine⟧ : VectS (Grass 1 2)) := fun _ => rfl

theorem hK_relation : hK + hK = hK * hK + 1 := by
  have h := congrArg (Algebra.GrothendieckAddGroup.of (M := VectS (Grass 1 2))) hopf_relation
  rw [map_add, map_add, KRing.of_mul] at h
  exact h

/-- **`(H - 1)² = 0`.** -/
theorem bott_sq : bott * bott = 0 := by
  unfold bott
  linear_combination (-1 : KZeroS (Grass 1 2)) * hK_relation

theorem rankKS_bott : rankKS bott = 0 := by
  unfold bott hK
  rw [map_sub]
  funext x
  rw [Pi.sub_apply, rankKS_of]
  change ((rankS (⟦hopfLine⟧ : VectS (Grass 1 2)) x : ℕ) : ℤ) - rankKS (Algebra.GrothendieckAddGroup.of vlineS) x = 0
  rw [rankKS_of]; rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Hopf
