module

public import StableAdams.AlgebraicTopology.GammaSpace.DiscretePiZero
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SuspensionSpectrum.ComponentClass
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Rectification
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.OmegaSpectrum
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Components of the same-universe coefficient spectrum

The two component-monoid presentations agree through their actual Segal
projections and fold. Group coefficients therefore give an Ω-spectrum, and
the ordered stable coefficient vertices are a bijection with the coefficients.

The component evaluation is reused from
`StableAdams.AlgebraicTopology.GammaSpace.DiscretePiZero`. No comparison with the universe-zero
Moore stable classes is used.
-/

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.SuspensionSpectrumHomEquiv
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalCoefficientComponents

section Monoid
variable (M : Type u) [AddCommMonoid M]

/-- The coefficient Γ-space in the actual coherent special-Γ model. -/
abbrev coefficientSpecial : CoherentGamma.SpecialGamma.{u} := GrouplikeOmegaSpectrum.spB (gammaSpace M) (isSpecial M)

/-- The coherent and the direct component multiplications use the same fold vertex. -/
theorem component_multiplications (a b : (gammaSpace M).level 1 |>.π₀) :
    CoherentGamma.pMul (coefficientSpecial M) a b =
      GammaSpace.piZeroMul (isSpecial M) a b := by
  obtain ⟨x, ha, hb⟩ := GammaSpace.exists_vertex_two (isSpecial M) a b
  have hc := CoherentGamma.pMul_mk (coefficientSpecial M) x
  change CoherentGamma.pMul (coefficientSpecial M)
    (SSet.π₀.mk ((gammaSpace M).act (FinPt.proj 2 0) _ x))
    (SSet.π₀.mk ((gammaSpace M).act (FinPt.proj 2 1) _ x)) =
      SSet.π₀.mk ((gammaSpace M).act (FinPt.fold 2) _ x) at hc
  exact ((congrArg₂ (CoherentGamma.pMul (coefficientSpecial M)) ha.symm hb.symm).trans hc).trans
    (GammaSpace.piZeroMul_eq (isSpecial M) x ha hb).symm

/-- Coefficient evaluation preserves the actual coherent component multiplication. -/
def coherentComponentMulEquiv :
    (CoherentGamma.lev (coefficientSpecial M) 1).π₀ ≃* Multiplicative M where
  toEquiv := Equiv.ofBijective (fun a => Multiplicative.ofAdd (evalOne M a))
    (Multiplicative.ofAdd.bijective.comp (evalOne_bijective M))
  map_mul' a b := by
    change Multiplicative.ofAdd (evalOne M (CoherentGamma.pMul (coefficientSpecial M) a b)) = _
    let := (gammaSpace M).piZeroCommMonoid (isSpecial M)
    exact (congrArg (fun c => Multiplicative.ofAdd (evalOne M c))
      (component_multiplications M a b)).trans ((piZeroMulEquiv M).map_mul a b)

/-- The realized coherent component monoid is the original coefficient monoid. -/
def realizedComponentMulEquiv : CoherentGamma.PiZero (coefficientSpecial M) ≃* Multiplicative M where
  toEquiv := (CoherentGamma.piZeroEquiv (coefficientSpecial M)).trans
    (coherentComponentMulEquiv M).toEquiv
  map_mul' a b := by
    change coherentComponentMulEquiv M (CoherentGamma.piZeroEquiv (coefficientSpecial M) (a * b)) = _
    rw [CoherentGamma.piZeroEquiv_mul, map_mul]
    rfl
end Monoid

section Group
variable (M : Type u) [AddCommGroup M]

/-- Group coefficients are grouplike in the actual realized coherent model. -/
theorem coefficient_grouplike : CoherentGamma.IsGrouplike (coefficientSpecial M) := by
  intro a
  let e := realizedComponentMulEquiv M
  apply isUnit_iff_exists_inv.mpr
  refine ⟨e.symm ((e a)⁻¹), e.injective ?_⟩
  rw [map_mul, e.apply_symm_apply, mul_inv_cancel, map_one]

/-- The actual same-universe Segal spectrum of group coefficients is an Ω-spectrum. -/
theorem coefficient_isOmegaSpectrum : (gammaSpace M).nabla.IsOmegaSpectrum :=
  GrouplikeOmegaSpectrum.nabla_isOmegaSpectrum_of_grouplike (isSpecial M) (coefficient_grouplike M)

/-- A coefficient as the literal level-zero vertex through the Segal zero isomorphism. -/
def coefficientVertex (m : M) : ((gammaSpace M).nabla.E 0).obj (op ⦋0⦌) :=
  (((gammaSpace M).nablaZeroIso.inv).app (op ⦋0⦌)).toFun (single m)

/-- Its actual ordered stable component class. -/
def coefficientClass (m : M) : (gammaSpace M).nabla.stableHomotopyGroup 0 :=
  vertexStable (gammaSpace M).nabla (coefficientVertex M m)

/-- The ordered stable coefficient classes distinguish all coefficients and exhaust stable π₀. -/
theorem coefficientClass_bijective : Function.Bijective (coefficientClass M) := by
  let e : M ≃ ((gammaSpace M).level 1).π₀ :=
    letI := (gammaSpace M).piZeroCommMonoid (isSpecial M)
    (piZeroMulEquiv M).toEquiv.symm
  let z := PtSSet.toSSet.mapIso (gammaSpace M).nablaZeroIso.symm
  have hz : Function.Bijective (SSet.mapπ₀ z.hom) := by
    exact Models.mapπ₀_bijective_of_iso z
  have heq : coefficientClass M = componentStable (gammaSpace M).nabla ∘ SSet.mapπ₀ z.hom ∘ e := by
    funext m
    rfl
  rw [heq]
  exact (componentStable_bijective (coefficient_isOmegaSpectrum M)).comp (hz.comp e.bijective)
end Group

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalCoefficientComponents
