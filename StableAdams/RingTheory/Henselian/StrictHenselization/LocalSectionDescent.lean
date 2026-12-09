/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.RingTheory.Henselian.StrictHenselization.SectionDescent
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Descent of local sections from the strict henselization to a stage

* `FPProd.S`, **`FPProd.fp_prod`** (namespace `StableAdams.EtaleHomotopyType.ConstructibleEffacement.FPProd`): `C × D` is finitely presented over `B` when `C` and `D` are (Mathlib
  `Algebra.FinitePresentation.pi` along a `Bool`-indexed family).
* **`exists_stage_local_hom`**: let `e` be an idempotent of `Sh(A, Ω) ⊗_A B` and `ψ : C → (Sh ⊗_A B) ⧸ (1 - e)` a
  ring map under `B`, with `C` finitely presented over `B`. Then for some pointed étale neighbourhood `N` there are an
  idempotent `ε` of `N ⊗_A B` with `θ ε = e` and `g : C → (N ⊗_A B) ⧸ (1 - ε)` under `B` with `θ̄ ∘ g = ψ`.

  Write `Sh ⊗_A B ≃ (Sh ⊗_A B) ⧸ (1 - e) × (Sh ⊗_A B) ⧸ (e)` (Mathlib `prodQuotientOfIsIdempotentElem`) and let
  `σ : C × B → Sh ⊗_A B` be `ψ` on the first factor and the inclusion of `B` on the second. `σ` is a map under `B`,
  so it comes from a stage (`exists_stage_hom`), `g₀ : C × B → N ⊗_A B`. Then `ε = g₀(1, 0)` and
  `g(c) = g₀(c, 0) mod (1 - ε)`.

With `exists_local_section_of_finite` (applied over `Sh`) this realizes the local refinement of étale
neighbourhoods across a finite map at a stage.
-/

noncomputable section

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement.FPProd
variable (B C D : Type) [CommRing B] [CommRing C] [CommRing D] [Algebra B C] [Algebra B D]

/-- The two factors indexed by `Bool`. -/
def S : Bool → Type
  | true => C
  | false => D

instance (b : Bool) : CommRing (S C D b) := match b with
  | true => inferInstanceAs (CommRing C)
  | false => inferInstanceAs (CommRing D)

instance (b : Bool) : Algebra B (S C D b) := match b with
  | true => inferInstanceAs (Algebra B C)
  | false => inferInstanceAs (Algebra B D)

/-- **A product of two finitely presented algebras is finitely presented.** -/
theorem fp_prod [Algebra.FinitePresentation B C] [Algebra.FinitePresentation B D] :
    Algebra.FinitePresentation B (C × D) := by
  have : ∀ b, Algebra.FinitePresentation B (S C D b) := fun b => match b with
    | true => inferInstanceAs (Algebra.FinitePresentation B C)
    | false => inferInstanceAs (Algebra.FinitePresentation B D)
  let e : (∀ b, S C D b) ≃ₐ[B] C × D :=
    { toFun := fun f => (f true, f false)
      invFun := fun p b => match b with
        | true => p.1
        | false => p.2
      left_inv := fun f => by funext b; cases b <;> rfl
      right_inv := fun p => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact Algebra.FinitePresentation.equiv e
end StableAdams.EtaleHomotopyType.ConstructibleEffacement.FPProd

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement
open StrictHenselization TensorProduct

set_option maxHeartbeats 4000000 in
/-- **Local sections over `Sh ⊗_A B` descend to a pointed étale neighbourhood.** Let `e` be an idempotent of
`Sh ⊗_A B` and `ψ : C → (Sh ⊗_A B) ⧸ (1 - e)` a map under `B` with `C` finitely presented over `B`. There are a
stage `N`, an idempotent `ε` of `N ⊗_A B` with `θ ε = e`, and a map `g : C → (N ⊗_A B) ⧸ (1 - ε)` under `B` whose
image under `θ` is `ψ`. -/
theorem exists_stage_local_hom (A : Type) [CommRing A] (Ω : Type) [Field Ω] [Algebra A Ω] (B : Type) [CommRing B]
    [Algebra A B] (C : Type) [CommRing C] [Algebra B C] [Algebra.FinitePresentation B C]
    {e : Sh A Ω ⊗[A] B} (he : IsIdempotentElem e)
    (ψ : C →+* (Sh A Ω ⊗[A] B) ⧸ Ideal.span {1 - e})
    (hψ : ψ.comp (algebraMap B C) =
      (Ideal.Quotient.mk _).comp (Algebra.TensorProduct.includeRight (R := A) (A := Sh A Ω) (B := B)).toRingHom) :
    ∃ (N : PtNbhd A Ω) (ε : N.P.Ring ⊗[A] B) (hε : IsIdempotentElem ε) (hθε : θ N ε = e)
      (g : C →+* (N.P.Ring ⊗[A] B) ⧸ Ideal.span {1 - ε}),
      g.comp (algebraMap B C) =
        (Ideal.Quotient.mk _).comp (Algebra.TensorProduct.includeRight (R := A) (A := N.P.Ring) (B := B)).toRingHom ∧
      ∀ c : C, Ideal.quotientMap (Ideal.span {1 - e}) (θ N).toRingHom
        (by
          rw [Ideal.span_le, Set.singleton_subset_iff]
          change θ N (1 - ε) ∈ Ideal.span {1 - e}
          rw [map_sub, map_one, hθε]
          exact Ideal.subset_span (Set.mem_singleton _)) (g c) = ψ c := by
  let T := Sh A Ω ⊗[A] B
  have he' : IsIdempotentElem (1 - e) := he.one_sub
  let Φ : T ≃ₐ[A] (T ⧸ Ideal.span {1 - e}) × T ⧸ Ideal.span {e} :=
    AlgEquiv.prodQuotientOfIsIdempotentElem A he' he (by ring) (by rw [sub_mul, one_mul, he.eq, sub_self])
  let iR := (Algebra.TensorProduct.includeRight (R := A) (A := Sh A Ω) (B := B)).toRingHom
  let σ : C × B →+* T := Φ.symm.toRingEquiv.toRingHom.comp
    (RingHom.prodMap ψ ((Ideal.Quotient.mk (Ideal.span {e})).comp iR))
  have hΦ : ∀ x : T, Φ x = (Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ x) := fun _ => rfl
  have hσ : σ.comp (algebraMap B (C × B)) = iR := by
    ext b
    apply Φ.injective
    change Φ (Φ.symm (ψ (algebraMap B C b), Ideal.Quotient.mk _ (iR b))) = Φ (iR b)
    rw [AlgEquiv.apply_symm_apply, hΦ]
    congr 1
    exact congrArg (fun f : B →+* _ => f b) hψ
  have : Algebra.FinitePresentation B (C × B) := FPProd.fp_prod B C B
  obtain ⟨N, g0, hg0, hθ⟩ := exists_stage_hom A Ω B (C × B) σ hσ
  let ε := g0 (1, 0)
  have hε : IsIdempotentElem ε := by
    change g0 (1, 0) * g0 (1, 0) = g0 (1, 0)
    rw [← map_mul, Prod.mk_mul_mk, one_mul, zero_mul]
  have hΦe : Φ e = (1, 0) := by
    rw [hΦ]
    refine Prod.ext ?_ ?_
    · change Ideal.Quotient.mk _ e = Ideal.Quotient.mk _ 1
      rw [Ideal.Quotient.eq]
      have : e - 1 = -(1 - e) := by ring
      rw [this]
      exact (Ideal.span {1 - e}).neg_mem (Ideal.subset_span (Set.mem_singleton _))
    · exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  have hθε : θ N ε = e := by
    have h1 : θ N ε = σ (1, 0) := congrArg (fun f : C × B →+* T => f (1, 0)) hθ
    rw [h1]
    apply Φ.injective
    rw [hΦe]
    change Φ (Φ.symm (ψ 1, Ideal.Quotient.mk _ (iR 0))) = (1, 0)
    rw [AlgEquiv.apply_symm_apply, map_one, map_zero, map_zero]
  let mkε := Ideal.Quotient.mk (Ideal.span {1 - ε})
  have hmkε : mkε ε = 1 := by
    rw [← map_one mkε, Ideal.Quotient.eq]
    have : ε - 1 = -(1 - ε) := by ring
    rw [this]
    exact (Ideal.span {1 - ε}).neg_mem (Ideal.subset_span (Set.mem_singleton _))
  let g : C →+* (N.P.Ring ⊗[A] B) ⧸ Ideal.span {1 - ε} :=
    { toFun := fun c => mkε (g0 (c, 0))
      map_one' := hmkε
      map_mul' := fun a b => by
        change mkε (g0 (a * b, 0)) = mkε (g0 (a, 0)) * mkε (g0 (b, 0))
        rw [← map_mul, ← map_mul, Prod.mk_mul_mk, zero_mul]
      map_zero' := by
        change mkε (g0 (0, 0)) = 0
        rw [show ((0 : C), (0 : B)) = 0 from rfl, map_zero, map_zero]
      map_add' := fun a b => by
        change mkε (g0 (a + b, 0)) = mkε (g0 (a, 0)) + mkε (g0 (b, 0))
        rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero] }
  refine ⟨N, ε, hε, hθε, g, ?_, ?_⟩
  · ext b
    change mkε (g0 (algebraMap B C b, 0)) = mkε ((1 : N.P.Ring) ⊗ₜ[A] b)
    have hsplit : ((algebraMap B C b, 0) : C × B) = algebraMap B (C × B) b * (1, 0) := by
      rw [Prod.algebraMap_apply, Prod.mk_mul_mk, mul_one, mul_zero]
    rw [hsplit, map_mul, map_mul]
    have h2 := congrArg (fun f : B →+* N.P.Ring ⊗[A] B => f b) hg0
    simp only [RingHom.comp_apply] at h2
    rw [h2]
    change mkε _ * mkε ε = _
    rw [hmkε, mul_one]
    rfl
  · intro c
    change Ideal.Quotient.mk _ (θ N (g0 (c, 0))) = ψ c
    have h1 : θ N (g0 (c, 0)) = σ (c, 0) := congrArg (fun f : C × B →+* T => f (c, 0)) hθ
    rw [h1]
    have h3 : Φ (σ (c, 0)) = (ψ c, Ideal.Quotient.mk _ (iR 0)) := AlgEquiv.apply_symm_apply _ _
    have h4 := congrArg Prod.fst h3
    rw [hΦ] at h4
    exact h4
end StableAdams.EtaleHomotopyType.ConstructibleEffacement
