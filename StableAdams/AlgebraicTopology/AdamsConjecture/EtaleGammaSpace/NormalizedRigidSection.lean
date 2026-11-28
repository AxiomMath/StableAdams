module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Normalization
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.UnnormalizedDiagram
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Zero gradings and the normalized Γ value

* `isZ J`: whether a grading `J : Fin n → ℕ` is zero (`isZ_eq_true`);
* `Abar n`: the normalized Γ value `Ā(𝐧)`, the underlying simplicial set of the normalization of
  `preGamma P hP E` at `𝐧`.
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  StableAdams.GammaSpaceHomotopyTheory Opposite

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

open GradedPermCat StrictPermCat

/-! ### Zero gradings and the normalized Γ value -/

variable {P : GradedPermCat (Over specC)} (hP : GoodFactors P) (hpt : P.BasepointFixed) (E : LFTSimp ⥤ SSet.{v})

/-- Whether a grading is zero. -/
@[irreducible] def isZ {n : ℕ} (J : Fin n → ℕ) : Bool := decide (∀ t, J t = 0)

lemma isZ_eq_true {n : ℕ} {J : Fin n → ℕ} : isZ J = true ↔ ∀ t, J t = 0 := by
  unfold isZ; simp

variable (z : ∀ k, ((preGamma P hP E).obj (FinPt.of 0)).obj k)

/-- The normalized Γ value `Ā(𝐧)` as a simplicial set. -/
noncomputable abbrev Abar (n : ℕ) : SSet.{v} :=
  PtSSet.toSSet.obj ((normFunctor (preGamma P hP E) z).obj (FinPt.of n))

variable {m n : ℕ}

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
