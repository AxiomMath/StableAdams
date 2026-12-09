module

public import StableAdams.RingTheory.ConvergentPowerSeries.Germ.PolynomialLocalRing
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic tensor ring `T = B ⊗[P] anGermAt y`

With `P = MvPolynomial (Fin n) ℂ` and `g : P →ₐ[ℂ] B`: the `P`-algebra structures on `B` through
`g` (`algB`), on `anGermAt y` through `polyAt y` (`algA`) and on `ℂ` through evaluation at `y`
(`algC`); the tensor ring `Tens g y = B ⊗[P] anGermAt y`; and its `anGermAt y`-algebra structure
through the right factor (`rightHom`).
-/

noncomputable section

open Filter Topology IsLocalRing TensorProduct

namespace StableAdams.AlgebraicPermutativeCategories.GermAlgebra

open StableAdams.EtaleHomotopyType.AnalyticLocal

variable {n : ℕ}

/-! ### The tensor ring -/

section Tensor

variable {B : Type} [CommRing B] [Algebra ℂ B] (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) (y : Fin n → ℂ)

/-- `B` as a `P`-algebra through `g`. -/
abbrev algB : Algebra (MvPolynomial (Fin n) ℂ) B := g.toRingHom.toAlgebra
abbrev algA : Algebra (MvPolynomial (Fin n) ℂ) (anGermAt y) := (polyAt y).toRingHom.toAlgebra
/-- `ℂ` as a `P`-algebra through evaluation at `y`. -/
abbrev algC : Algebra (MvPolynomial (Fin n) ℂ) ℂ := (evY y).toRingHom.toAlgebra

/-- The analytic tensor ring `T = B ⊗[P] anGermAt y`. -/
abbrev Tens : Type :=
  letI := algB g
  letI := algA y
  B ⊗[MvPolynomial (Fin n) ℂ] anGermAt y

variable (x : B →ₐ[ℂ] ℂ) (hx : ∀ p, x (g p) = evY y p)

/-! ### The right factor -/

section Classification

variable (hfin : g.toRingHom.Finite)
include hfin

/-- The `A_y`-algebra structure of `T` through the right factor. -/
abbrev rightHom : anGermAt y →+* Tens g y :=
  letI := algB g; letI := algA y
  (Algebra.TensorProduct.includeRight : anGermAt y →ₐ[MvPolynomial (Fin n) ℂ] _).toRingHom

end Classification

end Tensor

end StableAdams.AlgebraicPermutativeCategories.GermAlgebra
