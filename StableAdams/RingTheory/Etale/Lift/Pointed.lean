/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.Etale.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Linter.Style
import StableAdams.RingTheory.Etale.Lift.StandardEtale
import StableAdams.RingTheory.Etale.Lift.BaseChange

@[expose] public section

/-!
# Pointed lifting of étale algebras along surjections (affine neighbourhood lifting)

Let `A ⟶ Ā` be surjective, `S` an étale `Ā`-algebra and `ψ : S →+* Ω` a point with values in a
field. **`exists_pointed_lift`** gives:

* an étale `A`-algebra `B` (a standard étale `P.Ring`), with a point `χ : B →+* Ω` over the
  induced point of `A`;
* an `Ā`-algebra map `θ : S ⟶ Ā ⊗[A] B` (through `S ⟶ S_h ≅ P̄.Ring ≅ Ā ⊗[A] B`);
* the point `ρ : Ā ⊗[A] B →+* Ω` induced by the points of `Ā` and `B`, with `ρ ∘ θ = ψ`.

In affine terms (`Y = Spec A`, closed `X = Spec Ā`), `Spec B ⟶ Y` is an étale neighbourhood of
the point, and `Spec B ×_Y X = Spec(Ā ⊗ B) ⟶ Spec S` maps the base-changed point to the given
point of `Spec S`. This is condition (1) of the cofinality criterion `isIso_stalkMap_of_exists` in the affine case.
-/

noncomputable section

universe u

open Polynomial TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace StandardEtalePair

/-- **Pointed affine lifting of étale algebras along a surjection.** -/
theorem exists_pointed_lift {A Ab : Type u} [CommRing A] [CommRing Ab] [Algebra A Ab]
    (hsurj : Function.Surjective (algebraMap A Ab)) {S : Type u} [CommRing S] [Algebra Ab S]
    [Algebra.Etale Ab S] {Ω : Type u} [Field Ω] (ψ : S →+* Ω) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra.Etale A B)
      (χ : B →+* Ω) (θ : S →ₐ[Ab] Ab ⊗[A] B) (ρ : Ab ⊗[A] B →+* Ω),
      χ.comp (algebraMap A B) = (ψ.comp (algebraMap Ab S)).comp (algebraMap A Ab) ∧
      ρ.comp Algebra.TensorProduct.includeLeftRingHom = ψ.comp (algebraMap Ab S) ∧
      ρ.comp (Algebra.TensorProduct.includeRight (R := A) (A := Ab) (B := B)).toRingHom = χ ∧
      ρ.comp θ.toRingHom = ψ := by
  let : Algebra S Ω := ψ.toAlgebra
  let : Algebra Ab Ω := (ψ.comp (algebraMap Ab S)).toAlgebra
  have : IsScalarTower Ab S Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Algebra A Ω := ((algebraMap Ab Ω).comp (algebraMap A Ab)).toAlgebra
  have : IsScalarTower A Ab Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hQ : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨h, hh, Pb, P, k, ⟨e⟩, hf, hg⟩ := exists_localization_lift (algebraMap A Ab) hsurj
    (RingHom.ker ψ)
  have hu : ∀ y : Submonoid.powers h, IsUnit ((IsScalarTower.toAlgHom Ab S Ω) y) := by
    rintro ⟨_, n, rfl⟩
    have : ψ h ≠ 0 := fun h0 => hh (RingHom.mem_ker.2 h0)
    show IsUnit (ψ (h ^ n))
    rw [map_pow]
    exact (isUnit_iff_ne_zero.2 this).pow n
  let ψh : Localization.Away h →ₐ[Ab] Ω := IsLocalization.liftAlgHom hu
  let ψb : Pb.Ring →ₐ[Ab] Ω := ψh.comp e.symm.toAlgHom
  have hT : algebraMap A Ω = (algebraMap Ab Ω).comp (algebraMap A Ab) := rfl
  let χ : P.Ring →ₐ[A] Ω := (homEquivOfMap (algebraMap A Ab) hf hg hT).symm ψb
  let ρ : Ab ⊗[A] P.Ring →ₐ[Ab] Ω :=
    Algebra.TensorProduct.lift (Algebra.ofId Ab Ω) χ (fun _ _ => Commute.all _ _)
  let θ : S →ₐ[Ab] Ab ⊗[A] P.Ring :=
    (baseChangeEquiv hf hg).symm.toAlgHom.comp
      (e.toAlgHom.comp (IsScalarTower.toAlgHom Ab S (Localization.Away h)))
  have hρb : ρ.comp (baseChangeEquiv hf hg).symm.toAlgHom = ψb := by
    apply Pb.hom_ext
    have h1 : (baseChangeEquiv hf hg).symm Pb.X = (1 : Ab) ⊗ₜ[A] P.X := by
      rw [AlgEquiv.symm_apply_eq, baseChangeEquiv_tmul_X]
    have h2 : χ P.X = ψb Pb.X := by
      rw [← homEquivOfMap_apply_X (algebraMap A Ab) hf hg hT χ, Equiv.apply_symm_apply]
    show ρ ((baseChangeEquiv hf hg).symm Pb.X) = ψb Pb.X
    rw [h1]
    simp [ρ, h2]
  refine ⟨P.Ring, inferInstance, inferInstance, inferInstance, χ.toRingHom, θ, ρ.toRingHom,
    ?_, ?_, ?_, ?_⟩
  · exact χ.comp_algebraMap
  · ext a
    simp [ρ, Algebra.ofId_apply]
    rfl
  · ext b
    simp [ρ]
  · ext s
    have key : ∀ y, ρ ((baseChangeEquiv hf hg).symm y) = ψb y := fun y =>
      congrArg (fun φ : Pb.Ring →ₐ[Ab] Ω => φ y) hρb
    show ρ ((baseChangeEquiv hf hg).symm (e (algebraMap S (Localization.Away h) s))) = ψ s
    rw [key]
    show ψh (e.symm (e (algebraMap S (Localization.Away h) s))) = ψ s
    rw [AlgEquiv.symm_apply_apply]
    exact IsLocalization.lift_eq _ s

end StandardEtalePair

end StableAdams.EtaleHomotopyType
