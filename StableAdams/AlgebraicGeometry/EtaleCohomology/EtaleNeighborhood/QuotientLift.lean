/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Linter.Style
import StableAdams.RingTheory.Etale.Lift.Pointed

@[expose] public section

/-!
# Pointed lifting of étale neighbourhoods along `Spec Ā ⟶ Spec A` (scheme form)

For `A ⟶ Ā` surjective, an étale `Ā`-algebra `S` and a point `ψ : S →+* Ω`,
**`exists_spec_lift`** gives:
* an étale `A`-algebra `B` and a point `χ` of `B` over the point of `A`;
* `g : Spec B ×_{Spec A} Spec Ā ⟶ Spec S` over `Spec Ā`;
* for the point `(χ, ψ|_Ā)` of the fibre product, `g ∘ (χ, ψ|_Ā) = Spec ψ`.

This is condition (1) of the cofinality criterion `isIso_stalkMap_of_exists` for `Spec Ā ⟶ Spec A` and étale
neighbourhoods of the form `Spec S`, built from `exists_pointed_lift` and Mathlib's
`pullbackSpecIso`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct CommRingCat

namespace StableAdams.EtaleHomotopyType

namespace StandardEtalePair

/-- **Pointed lifting of affine étale neighbourhoods along `Spec Ā ⟶ Spec A`.** -/
theorem exists_spec_lift {A Ab : Type u} [CommRing A] [CommRing Ab] [Algebra A Ab]
    (hsurj : Function.Surjective (algebraMap A Ab)) {S : Type u} [CommRing S] [Algebra Ab S]
    [Algebra.Etale Ab S] {Ω : Type u} [Field Ω] (ψ : S →+* Ω) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra.Etale A B) (χ : B →+* Ω)
      (g : pullback (Spec.map (ofHom (algebraMap A B))) (Spec.map (ofHom (algebraMap A Ab))) ⟶
        Spec (.of S)),
      χ.comp (algebraMap A B) = (ψ.comp (algebraMap Ab S)).comp (algebraMap A Ab) ∧
      g ≫ Spec.map (ofHom (algebraMap Ab S)) = pullback.snd _ _ ∧
      ∀ h : Spec.map (ofHom χ) ≫ Spec.map (ofHom (algebraMap A B)) =
          Spec.map (ofHom (ψ.comp (algebraMap Ab S))) ≫ Spec.map (ofHom (algebraMap A Ab)),
        pullback.lift _ _ h ≫ g = Spec.map (ofHom ψ) := by
  obtain ⟨B, _, _, _, χ, θ, ρ, h1, h2, h3, h4⟩ := exists_pointed_lift hsurj ψ
  let c := Algebra.TensorProduct.comm A Ab B
  let θ' : S →+* B ⊗[A] Ab := c.toRingHom.comp θ.toRingHom
  let ρ' : B ⊗[A] Ab →+* Ω := ρ.comp c.symm.toRingHom
  let g := (pullbackSpecIso A B Ab).hom ≫ Spec.map (ofHom θ')
  have hθ' : θ'.comp (algebraMap Ab S) =
      (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := Ab)).toRingHom := by
    ext a
    show c (θ (algebraMap Ab S a)) = 1 ⊗ₜ[A] a
    rw [θ.commutes, Algebra.TensorProduct.algebraMap_apply]
    simp [c]
  have hρl : ρ'.comp (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := B) (B := Ab)) = χ := by
    rw [← h3]
    ext b
    simp [ρ', c]
  have hρr : ρ'.comp (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := Ab)).toRingHom =
      ψ.comp (algebraMap Ab S) := by
    rw [← h2]
    ext a
    simp [ρ', c]
  have hρθ : ρ'.comp θ' = ψ := by
    rw [← h4]
    ext s
    simp [ρ', θ', c]
  refine ⟨B, inferInstance, inferInstance, inferInstance, χ, g, h1, ?_, fun h => ?_⟩
  · rw [Category.assoc, ← Spec.map_comp, ← ofHom_comp, hθ']
    exact pullbackSpecIso_hom_snd A B Ab
  · have hl : pullback.lift _ _ h = Spec.map (ofHom ρ') ≫ (pullbackSpecIso A B Ab).inv := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp,
          ← ofHom_comp, hρl]
      · rw [pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp,
          ← ofHom_comp]
        exact congrArg (fun φ : Ab →+* Ω => Spec.map (ofHom φ)) hρr.symm
    rw [hl, Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp, ← ofHom_comp, hρθ]

end StandardEtalePair

end StableAdams.EtaleHomotopyType
