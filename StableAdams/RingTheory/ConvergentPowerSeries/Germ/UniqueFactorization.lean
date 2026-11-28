module

public import StableAdams.RingTheory.ConvergentPowerSeries.Germ.TensorEval
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.RingTheory.ConvergentPowerSeries.Rueckert.UniqueFactorization

@[expose] public section

/-!
# The analytic germ rings are factorial and normal

From the Rückert theorem
`Analytic.instUniqueFactorizationMonoidConv` through `evalEquiv` and `transEquiv`: `anGerm n` and every
`anGermAt y` are unique factorization domains, hence integrally closed, for every `n` (including `0`). This is the
base case `B = P` of the normality chain and the normal base ring needed by the codimension-one/reflexivity route.
-/

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.GermAlgebra

open StableAdams.EtaleHomotopyType.AnalyticLocal

variable {n : ℕ}

instance anGerm_ufd : UniqueFactorizationMonoid (anGerm n) :=
  (evalEquiv n).toMulEquiv.uniqueFactorizationMonoid inferInstance

instance anGermAt_ufd (y : Fin n → ℂ) : UniqueFactorizationMonoid (anGermAt y) :=
  (transEquiv y).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance

end StableAdams.AlgebraicPermutativeCategories.GermAlgebra

namespace StableAdams.AlgebraicPermutativeCategories.GermAlgebra

open StableAdams.EtaleHomotopyType.AnalyticLocal

variable {n : ℕ}

/-- **`anGermAt y` is flat over `P`** for the action `(polyAt y).toRingHom.toAlgebra`
(composite of the flat localization `P → R_y` and the faithfully flat `R_y → anGermAt y`). -/
theorem flat_polyAt (y : Fin n → ℂ) :
    letI := algA y
    Module.Flat (MvPolynomial (Fin n) ℂ) (anGermAt y) := by
  letI := algA y
  letI := algAt y
  haveI := faithfullyFlat_locAt y
  haveI : IsScalarTower (MvPolynomial (Fin n) ℂ) (Ry y) (anGermAt y) :=
    IsScalarTower.of_algebraMap_eq fun p => (locAt_algebraMap y p).symm
  haveI : Module.Flat (MvPolynomial (Fin n) ℂ) (Ry y) := IsLocalization.flat (Ry y) (mY y).primeCompl
  exact Module.Flat.trans (MvPolynomial (Fin n) ℂ) (Ry y) (anGermAt y)

end StableAdams.AlgebraicPermutativeCategories.GermAlgebra
