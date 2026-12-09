module

public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Shear
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.ModelStructure
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Grouplikeness from a weak shear map

`isGrouplike_of_shear`: a special Γ-space in `SpecialGamma.{u}` whose shear map `shG` is a weak
equivalence is grouplike.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.BFGamma StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
 StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
open StableAdams.GammaSpaceHomotopyTheory.GammaSpaceShearMap hiding psiS psiS_fibre sShear sShear_conj segW segalMap_two shG shW shW_zR spow2_sShear zLm_seg zLm_shG

attribute [local instance] bfModel

/-! ### Grouplikeness from the shear -/

/-- **A special Γ-space with weak shear is grouplike** (any universe). -/
theorem isGrouplike_of_shear (X : SpecialGamma.{u}) (h : SSetW.IsWeakEquivalence (shG X.obj)) :
    IsGrouplike X := by
  rw [isGrouplike_iff]
  intro a
  obtain ⟨x, hx⟩ := SSet.π₀.mk_surjective (piZeroEquiv X a)
  let v : (SSetPow (lev X 1) 2) _⦋0⦌ := ![x, basepoint X]
  obtain ⟨c, hc⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk v)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have h0 := congrArg (SSet.mapπ₀ (evP (Y := lev X 1) 0)) hc
  have h1 := congrArg (SSet.mapπ₀ (evP (Y := lev X 1) 1)) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h0 h1
  change SSet.π₀.mk (X.obj.act (FinPt.proj 2 0) _ z) = SSet.π₀.mk x at h0
  change SSet.π₀.mk (X.obj.act (FinPt.fold 2) _ z) = SSet.π₀.mk (basepoint X) at h1
  refine ⟨(piZeroEquiv X).symm (SSet.π₀.mk (X.obj.act (FinPt.proj 2 1) _ z)), ?_⟩
  apply (piZeroEquiv X).injective
  rw [piZeroEquiv_mul, Equiv.apply_symm_apply, ← hx, ← h0, π₀_mul_def, pMul_mk, h1]
  exact ((piZeroEquiv X).apply_symm_apply 1).symm

end StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum
