module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.AffineOfDenseOpen
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.CharPolyAlgebraization
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.Lemmas
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.CoverModelOfConnected
import StableAdams.RingTheory.Etale.FiberCount.NormalBase
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.ConnectedCovering
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.SingleCovering
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.Algebraization
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.FiniteEtaleAscent
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.Unibranch
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.FiberCharPoly
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Separation.ModerateGrowth
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Separation.SeparatingFunction
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `DenseOpenRE` from the analytic separation theorem

* `riemannExistenceAffine_away`: under `NormalUnibranch`, Riemann existence holds for
  `specOver ℂ[z][1/Δ]` for every nonzero `Δ`. The proof takes a connected finite covering
  `E → {Δ ≠ 0}` and proceeds as follows.
  * Separate a fibre by a holomorphic `σ` (`exists_sep_fibre_X`, from Hörmander's theorem).
  * σ has moderate growth (`moderate_of_holoX`).
  * Its fibre characteristic polynomial has coefficients in `ℂ[z][1/Δ]` (`exists_coeff_A`, by G1′).
  * At the separated fibre the resultant `r = Res(P, P')` is nonzero.
  * `ℂ[z][1/Δ][1/r][X]/P` is a finite étale model of `E` over `{r ≠ 0}` (`exists_alg_of_charP`).
  * The model extends across `{r = 0}` (`coverModel_connected_of_alg`).
* `denseOpenRE_of_normalUnibranch`: `DenseOpenRE` (with `Δ' = Δ`).
-/

noncomputable section

open Set Filter Topology Function Polynomial MeasureTheory
open StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV Artin

variable {n : ℕ}

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 6400000 in
/-- **Riemann existence for hypersurface complements**, under `NormalUnibranch`. -/
theorem riemannExistenceAffine_away (hUB : NormalUnibranch) {Δ : MvPolynomial (Fin n) ℂ}
    (hΔ : Δ ≠ 0) : RiemannExistenceAffine (specOver (Localization.Away Δ)) := by
  classical
  have hpow := powers_le_nonZeroDivisors_of_noZeroDivisors hΔ
  haveI : IsDomain (ADelta Δ) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers Δ) (S := ADelta Δ) hpow
  haveI : IsIntegrallyClosed (ADelta Δ) :=
    isIntegrallyClosed_of_isLocalization (ADelta Δ) (Submonoid.powers Δ) hpow
  haveI : Algebra.FiniteType ℂ (ADelta Δ) := finiteType_away (MvPolynomial (Fin n) ℂ) Δ
  refine riemannExistenceAffine_of_conn (ADelta Δ) fun E' _ _ _ fA hcov hfinA => ?_
  haveI : T2Space E' := t2Space_of_isSeparatedMap hcov.continuous hcov.isSeparatedMap
  letI : MeasurableSpace E' := borel E'
  haveI : BorelSpace E' := ⟨rfl⟩
  haveI : PreconnectedSpace (AffPt (ADelta Δ)) := preconnectedSpace_affPt _
  haveI : PreconnectedSpace (UDelta Δ) :=
    (deltaHomeo Δ).surjective.denseRange.preconnectedSpace (deltaHomeo Δ).continuous
  set q : E' → UDelta Δ := fun e => deltaHomeo Δ (fA e)
  have hq : IsCoveringMap q := hcov.homeomorph_comp (deltaHomeo Δ)
  have hfibre : ∀ w, q ⁻¹' {w} = fA ⁻¹' {(deltaHomeo Δ).symm w} := fun w => by
    ext e
    simp only [mem_preimage, mem_singleton_iff, q]
    exact (deltaHomeo Δ).toEquiv.apply_eq_iff_eq_symm_apply
  have hfinq : ∀ w, (q ⁻¹' {w}).Finite := fun w => by rw [hfibre]; exact hfinA _
  have hsurjA : Surjective fA := surjective_of_isCoveringMap hcov hfinA
  have hsurj : Surjective q := (deltaHomeo Δ).surjective.comp hsurjA
  obtain ⟨e₀⟩ := ‹Nonempty E'›
  set w₀ : UDelta Δ := q e₀
  obtain ⟨σ, hσH, ⟨N, hσL⟩, hσinj⟩ := exists_sep_fibre_X hq hfinq hsurj w₀
  obtain ⟨C, a, b, hmod⟩ := moderate_of_holoX hq hfinq hsurj ⟨w₀, w₀.2⟩ hσH hσL
  -- the degree
  set d := (hfinq w₀).toFinset.card
  have hd : ∀ w, (hfinq w).toFinset.card = d := fun w => by
    have h1 := natCard_fibre_eq hq w w₀
    rw [Nat.card_eq_card_finite_toFinset (hfinq w), Nat.card_eq_card_finite_toFinset (hfinq w₀)] at h1
    exact h1
  have hd0 : d ≠ 0 := by
    have : e₀ ∈ (hfinq w₀).toFinset := by simp [w₀]
    exact Finset.card_ne_zero.2 ⟨e₀, this⟩
  choose c hc using fun k => exists_coeff_A hq hfinq hΔ hsurj hσH hmod hd k
  set P := charP d c
  have hP : P.Monic := charP_monic d c
  have hrootq := charP_map hfinq hd hc
  have hroot : ∀ χ : AffPt (ADelta Δ), P.map (χ : ADelta Δ →ₐ[ℂ] ℂ).toRingHom =
      (((hfinA χ).toFinset.val.map σ).map fun t => X - Polynomial.C t).prod := by
    intro χ
    rw [hrootq χ]
    have e : (hfinq (deltaHomeo Δ χ)).toFinset = (hfinA χ).toFinset :=
      Set.Finite.toFinset_inj.2 (by rw [hfibre, Homeomorph.symm_apply_apply])
    rw [e]
  -- the resultant
  set χ₀ : AffPt (ADelta Δ) := (deltaHomeo Δ).symm w₀
  have hχ₀ : deltaHomeo Δ χ₀ = w₀ := Homeomorph.apply_symm_apply _ _
  have hprod : ∀ χ : AffPt (ADelta Δ),
      (((hfinq (deltaHomeo Δ χ)).toFinset.val.map σ).map fun t => X - Polynomial.C t).prod =
        ∏ i ∈ (hfinq (deltaHomeo Δ χ)).toFinset, (X - Polynomial.C (σ i)) := fun χ => by
    rw [Multiset.map_map]; rfl
  have hdeg : P.natDegree = d := by
    have h1 := hP.natDegree_map (χ₀ : ADelta Δ →ₐ[ℂ] ℂ).toRingHom
    rw [hrootq χ₀, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
      Finset.card_val, hd] at h1
    exact h1.symm
  obtain ⟨p₁, q₁, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant P (derivative P) le_rfl le_rfl
    (Or.inl (by rw [hdeg]; exact hd0))
  have hsep₀ : (P.map (χ₀ : ADelta Δ →ₐ[ℂ] ℂ).toRingHom).Separable := by
    rw [hrootq χ₀, hprod χ₀, separable_prod_X_sub_C_iff']
    intro x hx y hy hxy
    have hx' : q x = w₀ := by rw [← hχ₀]; simpa using hx
    have hy' : q y = w₀ := by rw [← hχ₀]; simpa using hy
    exact hσinj hx' hy' hxy
  have hr0 := resultant_derivative_ne_zero χ₀ hP hsep₀
  have hr : P.resultant (derivative P) ≠ 0 := fun h => hr0 (by rw [h, map_zero])
  have halg := exists_alg_of_charP fA hcov hfinA (hσH.continuous (isOpen_UDelta Δ) hq) hP hroot hpq
  exact coverModel_connected_of_alg hUB (ADelta Δ) hr E' fA hcov hfinA halg

/-- **`DenseOpenRE`**, under `NormalUnibranch`. -/
theorem denseOpenRE_of_normalUnibranch (hUB : NormalUnibranch) : DenseOpenRE :=
  fun _ Δ hΔ => ⟨Δ, hΔ, dvd_refl Δ, riemannExistenceAffine_away hUB hΔ⟩

end RDom

end StableAdams.EtaleHomotopyType
