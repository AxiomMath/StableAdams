/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import StableAdams.RingTheory.Henselian.StrictHenselization.EtaleNeighbourhood
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import StableAdams.RingTheory.Henselian.EtaleSectionFinite
import StableAdams.RingTheory.Henselian.StrictHenselization.LocalSectionDescent
import StableAdams.RingTheory.Henselian.StrictHenselization.StrictlyHenselian
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Refinement of étale neighbourhoods across a finite map, with prime tracking

**`exists_stage_refinement`** (L2): let `B` be finite over `A`, `C` étale over `B`, and `χ : C → Ω` a ring map to a
separably closed field of characteristic zero compatible with `A → Ω`. Then for some pointed étale neighbourhood `N`
of `A → Ω` there are an idempotent `ε` of `N ⊗_A B`, a ring map `g : C → (N ⊗_A B) ⧸ (1 - ε)` under `B`, and a prime
`P` of `(N ⊗_A B) ⧸ (1 - ε)` with `g⁻¹ P = ker χ` and `P ∩ N = ker N.φ`. So an étale neighbourhood `C` of the point
`ker χ` of the finite `B` is dominated, on a Zariski-open and closed piece, by the base change of an étale
neighbourhood of the image point of `A`.

Proof: over the strict henselization `S = Sh(A, Ω)`, `T = S ⊗_A B` is finite over `S` and `C' = T ⊗_B C` is étale over
`T`. The point `Φ ⊗ χ : C' → Ω` has kernel `Q'` lying over a maximal ideal of `T` (integral over `S`, contracting to
the maximal ideal of `S`). `exists_local_section_of_finite` gives `ψ : C' → T ⧸ (1 - e)` with `ψ⁻¹(M̄) = Q'`;
restricted to `C` and descended to a stage by `exists_stage_local_hom`, it gives `g`, and `P` is the pullback
of `M̄` along `θ̄`.
-/

noncomputable section

open IsLocalRing TensorProduct StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.StrictHenselization

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

set_option maxHeartbeats 8000000 in
/-- **L2: étale neighbourhoods across a finite map are refined at a stage, with the prescribed point.** For `B`
finite over `A`, `C` étale over `B` and a geometric point `χ : C → Ω` (`Ω` separably closed of characteristic zero),
there are a pointed étale neighbourhood `N` of `A → Ω`, an idempotent `ε` of `N ⊗_A B`, a map
`g : C → (N ⊗_A B) ⧸ (1 - ε)` under `B`, and a prime `P` of `(N ⊗_A B) ⧸ (1 - ε)` lying over `ker χ` on `C` and over
the point `ker N.φ` of `N`. -/
theorem exists_stage_refinement (A : Type) [CommRing A] (Ω : Type) [Field Ω] [Algebra A Ω] [IsSepClosed Ω]
    [CharZero Ω] (B : Type) [CommRing B] [Algebra A B] [Module.Finite A B] (C : Type) [CommRing C]
    [Algebra B C] [Algebra.Etale B C] (χ : C →+* Ω)
    (hχ : ∀ a : A, χ (algebraMap B C (algebraMap A B a)) = algebraMap A Ω a) :
    ∃ (N : PtNbhd A Ω) (ε : N.P.Ring ⊗[A] B) (_ : IsIdempotentElem ε)
      (g : C →+* (N.P.Ring ⊗[A] B) ⧸ Ideal.span {1 - ε}) (P : Ideal ((N.P.Ring ⊗[A] B) ⧸ Ideal.span {1 - ε}))
      (_ : P.IsPrime),
      g.comp (algebraMap B C) =
        (Ideal.Quotient.mk _).comp (Algebra.TensorProduct.includeRight (R := A) (A := N.P.Ring) (B := B)).toRingHom ∧
      P.comap g = RingHom.ker χ ∧
      P.comap ((Ideal.Quotient.mk _).comp
        (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := N.P.Ring) (B := B))) = RingHom.ker N.φ.toRingHom := by
  let S := Sh A Ω
  have : CharZero (ResidueField S) := charZero_residueField_sh
  have : IsSepClosed (ResidueField S) := isSepClosed_residueField (A := A) (Ω := Ω)
  let T := S ⊗[A] B
  let _ : Algebra B T := Algebra.TensorProduct.rightAlgebra
  let C' := T ⊗[B] C
  have : Algebra.Etale T C' := inferInstance
  have : Module.Finite S T := inferInstance
  -- the geometric point of `C'`
  let _ : Algebra B Ω := (χ.comp (algebraMap B C)).toAlgebra
  let ΦA : S →ₐ[A] Ω := { Φ (A := A) (Ω := Ω) with commutes' := Φ_algebraMap }
  let χB : B →ₐ[A] Ω := { χ.comp (algebraMap B C) with commutes' := hχ }
  let κT : T →ₐ[A] Ω := Algebra.TensorProduct.lift ΦA χB (fun _ _ => Commute.all _ _)
  have hκT1 : ∀ b : B, κT ((1 : S) ⊗ₜ[A] b) = χ (algebraMap B C b) := fun b => by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hκT2 : ∀ x : S, κT (x ⊗ₜ[A] (1 : B)) = Φ x := fun x => by
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  let κTB : T →ₐ[B] Ω := { κT with commutes' := fun b => hκT1 b }
  let gC : C →ₐ[B] Ω := { χ with commutes' := fun _ => rfl }
  let κC : C' →ₐ[B] Ω := Algebra.TensorProduct.lift κTB gC (fun _ _ => Commute.all _ _)
  let Q' := RingHom.ker κC.toRingHom
  have : Q'.IsPrime := RingHom.ker_isPrime _
  have hQT : Q'.comap (algebraMap T C') = RingHom.ker κT.toRingHom := by
    ext t
    change κC (t ⊗ₜ[B] (1 : C)) = 0 ↔ κT t = 0
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  have hMax : (Q'.comap (algebraMap T C')).IsMaximal := by
    rw [hQT]
    have : (RingHom.ker κT.toRingHom).IsPrime := RingHom.ker_isPrime _
    have : Algebra.IsIntegral S T := Algebra.IsIntegral.of_finite S T
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := S) _ ?_
    have : (RingHom.ker κT.toRingHom).comap (algebraMap S T) = maximalIdeal S := by
      ext x
      rw [mem_maximalIdeal_iff]
      change κT (x ⊗ₜ[A] (1 : B)) = 0 ↔ _
      rw [hκT2]
    rw [Ideal.under_def, this]
    exact maximalIdeal.isMaximal S
  -- the local section over the strict henselization
  obtain ⟨e, he, heM, heO, ψ, hψ1, hψ2⟩ := exists_local_section_of_finite (R := S) T C' Q' hMax
  set M := Q'.comap (algebraMap T C') with hMdef
  let incl : C →ₐ[B] C' := Algebra.TensorProduct.includeRight
  let ψC : C →+* T ⧸ Ideal.span {1 - e} := ψ.comp incl.toRingHom
  have hψC : ψC.comp (algebraMap B C) =
      (Ideal.Quotient.mk _).comp (Algebra.TensorProduct.includeRight (R := A) (A := S) (B := B)).toRingHom := by
    ext b
    change ψ (incl (algebraMap B C b)) = Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[A] b)
    rw [incl.commutes, IsScalarTower.algebraMap_apply B T C']
    exact congrArg (fun f : T →+* _ => f (algebraMap B T b)) hψ1
  -- descent to a stage
  obtain ⟨N, ε, hε, hθε, g, hg1, hg2⟩ := exists_stage_local_hom A Ω B C he ψC hψC
  let mkT := Ideal.Quotient.mk (Ideal.span {1 - e})
  have hle : Ideal.span {1 - ε} ≤ (Ideal.span {1 - e}).comap (θ N).toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change θ N (1 - ε) ∈ Ideal.span {1 - e}
    rw [map_sub, map_one, hθε]
    exact Ideal.subset_span (Set.mem_singleton _)
  let θbar := Ideal.quotientMap (Ideal.span {1 - e}) (θ N).toRingHom hle
  have hspan : Ideal.span {1 - e} ≤ M := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have hp : (M).IsPrime := hMax.isPrime
    have h0 : e * (1 - e) ∈ M := by
      rw [mul_sub, mul_one, he.eq, sub_self]
      exact M.zero_mem
    exact (hp.mem_or_mem h0).resolve_left heM
  have hker : RingHom.ker mkT ≤ M := by
    rw [Ideal.mk_ker]
    exact hspan
  have hMbar : (M.map mkT).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hcomapM : (M.map mkT).comap mkT = M := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hker
  let P := (M.map mkT).comap θbar
  have hP : P.IsPrime := Ideal.comap_isPrime θbar _
  refine ⟨N, ε, hε, g, P, hP, hg1, ?_, ?_⟩
  · ext c
    change θbar (g c) ∈ M.map mkT ↔ χ c = 0
    rw [hg2 c]
    change ψ (incl c) ∈ M.map mkT ↔ χ c = 0
    rw [hψ2]
    change κC ((1 : T) ⊗ₜ[B] c) = 0 ↔ _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  · ext x
    change θbar (Ideal.Quotient.mk _ (x ⊗ₜ[A] (1 : B))) ∈ M.map mkT ↔ N.φ x = 0
    have h1 : θbar (Ideal.Quotient.mk _ (x ⊗ₜ[A] (1 : B))) = mkT (toSh N x ⊗ₜ[A] (1 : B)) := by
      change mkT (θ N (x ⊗ₜ[A] (1 : B))) = _
      rw [θ, Algebra.TensorProduct.map_tmul]
      rfl
    rw [h1, ← Ideal.mem_comap, hcomapM]
    change (toSh N x ⊗ₜ[A] (1 : B)) ∈ M ↔ _
    rw [hQT]
    change κT (toSh N x ⊗ₜ[A] (1 : B)) = 0 ↔ _
    rw [hκT2]
    have := congrArg (fun f : N.P.Ring →+* Ω => f x) (Φ_comp_toSh (A := A) (Ω := Ω) N)
    simp only [RingHom.comp_apply] at this
    rw [this]
    rfl
end StableAdams.EtaleHomotopyType.ConstructibleEffacement
