/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
module

public import StableAdams.RingTheory.ConvergentPowerSeries.Rueckert.Basic
public import StableAdams.RingTheory.ConvergentPowerSeries.Weierstrass.Exponents
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.ConvergentPowerSeries.Units
import StableAdams.RingTheory.ConvergentPowerSeries.Weierstrass.Preparation
import StableAdams.RingTheory.ConvergentPowerSeries.Rueckert.WeierstrassQuotient

/-!
# The convergent Weierstrass preparation in `Conv K (m+1)`

`exists_preparation_conv`: a series `g ∈ Conv K (m+1)` that is `x_0`-regular of order `d` is
`g = u · W(x_0)` with `u` a unit and `W = weierstrassPolynomial d c` a Weierstrass polynomial whose
coefficients `c j ∈ Conv K m` have zero constant term. This is a standard step of the theory of the
ring of convergent series [GR65, Chapter II, §B].

The coefficient field `K` is `ℝ` or `ℂ` (`[RCLike K]`).
-/

public section

open MvPowerSeries Polynomial

namespace Analytic

variable {K : Type*} [RCLike K]

variable {m : ℕ}

section Preparation

/-- The convergent Weierstrass preparation for elements of `Conv K (m+1)`: a regular `g` is a unit
times the evaluation of a Weierstrass polynomial over `Conv K m`. -/
theorem exists_preparation_conv {g : Conv K (m + 1)} {d : ℕ}
    (hreg : IsRegularIn (g : MvPowerSeries (Fin (m + 1)) K) d) :
    ∃ (u : Conv K (m + 1)) (c : Fin d → Conv K m), IsUnit u ∧
      (∀ j, constantCoeff (c j : MvPowerSeries (Fin m) K) = 0) ∧
      g = u * convPolyEval K (weierstrassPolynomial d c) := by
  obtain ⟨u, c, hu, hu0, hc, hg, -⟩ := exists_unique_weierstrassPreparation g.2 hreg
  refine ⟨⟨u, hu⟩, fun j => ⟨c j, (hc j).1⟩, (isUnit_iff_constantCoeff_ne_zero hu).mpr hu0,
    fun j => (hc j).2, ?_⟩
  apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_convPolyEval_weierstrassPolynomial]
  exact hg

end Preparation

end Analytic
