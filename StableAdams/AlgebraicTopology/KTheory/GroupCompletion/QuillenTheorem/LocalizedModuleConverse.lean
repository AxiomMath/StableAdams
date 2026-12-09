module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.BGLHomology
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.RectifiedMonoidMap
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.RectifiedTranslation
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Localization data: converse, transport, and the rectified-unit criterion

For `R`-linear `φ : M → M`, `ψ : N → N` and an intertwiner `u`:

* **`surj_of_isLocalizedModule`**, **`inj_of_isLocalizedModule`**, **`seqData_of_isLocalizedModule`**: if `u` is the
  localization at the powers of `X` (with `X` acting by `φ`, `ψ`) and `ψ` is bijective, the sequential-colimit data
  `SeqData φ ψ u` hold (converse of `SeqLoc.isLocalizedModule_X`);
* **`seqData_congr`**: `SeqData` transports along linear isomorphisms compatible with `φ`, `ψ`, `u`;
* **`sUnitSpec_stable_of_rect_seq`**: the literal `sUnitSpec` is a stable weak equivalence as soon as, in every degree
  `q`, `H_q` of the rectified unit `rMap` is the sequential colimit along right translation by a vertex `ℓ`
  (`SeqData` of `H_q(rTr ℓ)`, `H_q(rTrVia rMap ℓ)`, `H_q(kVia rMap)`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial Polynomial Module

namespace StableAdams.ConnectiveComplexKTheory.KGeom.SeqLoc

variable {R : Type} [CommRing R] {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {φ : M →ₗ[R] M} {ψ : N →ₗ[R] N} (u : M →ₗ[R] N) (hu : u ∘ₗ φ = ψ ∘ₗ u)

/-- Every class of the localization comes from the source after a power of the action. -/
theorem surj_of_isLocalizedModule
    (hL : IsLocalizedModule (Submonoid.powers (X : R[X])) (intertwineX u hu)) (y : N) :
    ∃ k x, (ψ ^ k) y = u x := by
  obtain ⟨⟨m, s⟩, h⟩ := hL.surj (AEval'.of ψ y)
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
  obtain ⟨x, rfl⟩ := (AEval'.of φ).surjective m
  refine ⟨k, x, (AEval'.of ψ).injective ?_⟩
  change (s : R[X]) • AEval'.of ψ y = intertwineX u hu (AEval'.of φ x) at h
  rw [← hk, X_pow_smul_of', intertwineX_of] at h
  exact h

/-- Classes identified in the localization are identified after a power of the action. -/
theorem inj_of_isLocalizedModule
    (hL : IsLocalizedModule (Submonoid.powers (X : R[X])) (intertwineX u hu)) (x x' : M) (h : u x = u x') :
    ∃ k, (φ ^ k) x = (φ ^ k) x' := by
  have h' : intertwineX u hu (AEval'.of φ x) = intertwineX u hu (AEval'.of φ x') := by
    rw [intertwineX_of, intertwineX_of, h]
  obtain ⟨s, hs⟩ := hL.exists_of_eq h'
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
  refine ⟨k, (AEval'.of φ).injective ?_⟩
  change (s : R[X]) • AEval'.of φ x = (s : R[X]) • AEval'.of φ x' at hs
  rw [← hk, X_pow_smul_of', X_pow_smul_of'] at hs
  exact hs

/-- **Localization at `X` gives the sequential-colimit data.** -/
theorem seqData_of_isLocalizedModule (hψ : Function.Bijective ψ)
    (hL : IsLocalizedModule (Submonoid.powers (X : R[X])) (intertwineX u hu)) : SeqData φ ψ u :=
  ⟨hu, hψ, surj_of_isLocalizedModule u hu hL, inj_of_isLocalizedModule u hu hL⟩

variable {M' N' : Type} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- **Transport of sequential-colimit data along linear isomorphisms.** -/
theorem seqData_congr (eM : M ≃ₗ[R] M') (eN : N ≃ₗ[R] N') {φ' : M' →ₗ[R] M'} {ψ' : N' →ₗ[R] N'}
    {u' : M' →ₗ[R] N'} (hφ : ∀ x, eM (φ x) = φ' (eM x)) (hψ : ∀ y, eN (ψ y) = ψ' (eN y))
    (hu' : ∀ x, eN (u x) = u' (eM x)) (h : SeqData φ ψ u) : SeqData φ' ψ' u' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hφk : ∀ k x, eM ((φ ^ k) x) = (φ' ^ k) (eM x) := fun k x =>
    u_pow_apply (eM : M →ₗ[R] M') (LinearMap.ext hφ) k x
  have hψk : ∀ k y, eN ((ψ ^ k) y) = (ψ' ^ k) (eN y) := fun k y =>
    u_pow_apply (eN : N →ₗ[R] N') (LinearMap.ext hψ) k y
  refine ⟨LinearMap.ext fun x' => ?_, ?_, fun y' => ?_, fun x₁ x₂ hx => ?_⟩
  · obtain ⟨x, rfl⟩ := eM.surjective x'
    change u' (φ' (eM x)) = ψ' (u' (eM x))
    rw [← hφ, ← hu', ← hu', ← hψ]
    exact congrArg eN (LinearMap.congr_fun h1 x)
  · have : ⇑ψ' = eN ∘ ψ ∘ eN.symm := funext fun y => by
      simp only [Function.comp_apply, hψ, LinearEquiv.apply_symm_apply]
    rw [this]
    exact eN.bijective.comp (h2.comp eN.symm.bijective)
  · obtain ⟨k, x, hx⟩ := h3 (eN.symm y')
    refine ⟨k, eM x, ?_⟩
    rw [← hu', ← hx, hψk, LinearEquiv.apply_symm_apply]
  · obtain ⟨a, rfl⟩ := eM.surjective x₁
    obtain ⟨b, rfl⟩ := eM.surjective x₂
    rw [← hu', ← hu'] at hx
    obtain ⟨k, hk⟩ := h4 a b (eN.injective hx)
    exact ⟨k, by rw [← hφk, ← hφk, hk]⟩

end StableAdams.ConnectiveComplexKTheory.KGeom.SeqLoc

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.GammaSpaceHomotopyTheory RectBar SBar StableAdams.ConnectiveComplexKTheory.HomologicalFibre StableAdams.ConnectiveComplexKTheory.KGeom

/-- **The actual unit is a stable weak equivalence as soon as `H_*` of its rectification is the sequential colimit
along right translation by a vertex, in every degree.** -/
theorem sUnitSpec_stable_of_rect_seq (ℓ : rMonK.obj (op ⦋0⦌))
    (hS : ∀ q, SeqData (SSet.homologyMap (rTr ℓ).g Zc q).hom (SSet.homologyMap (rTrVia rMap ℓ).g Zc q).hom
      (SSet.homologyMap (kVia rMap).g Zc q).hom) :
    Spectrum.IsStableWeakEquivalence sUnitSpec :=
  sUnitSpec_stable_of_rect_loc ℓ
    (fun q y => by
      obtain ⟨k, x, hx⟩ := (hS q).2.2.1 y
      exact ⟨k, x, (Module.End.pow_apply _ k y).symm.trans hx⟩)
    (fun q x x' h => by
      obtain ⟨k, hk⟩ := (hS q).2.2.2 x x' h
      exact ⟨k, (Module.End.pow_apply _ k x).symm.trans (hk.trans (Module.End.pow_apply _ k x'))⟩)

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
