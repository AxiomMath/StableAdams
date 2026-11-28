/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.Henselian.FiniteDecomposition
import StableAdams.RingTheory.Henselian.FiniteLocal
import StableAdams.AlgebraicGeometry.Morphisms.EtaleSectionFinite
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local sections of étale algebras over finite algebras on a strictly henselian base

* `StandardEtalePair.exists_hasMap_residue`: Hensel lifting of a standard étale residue point, remembering that the
  lift reduces to the given point (the project's `exists_hasMap_of_henselian` with the residue recorded).
* **`Algebra.Etale.exists_algHom_residue`**: over a henselian local ring `R`, every `R`-algebra map `S → κ(R)` from
  an étale `S` is the reduction of a section `S → R`.
* **`exists_local_section_of_finite`**: let `R` be henselian local with separably closed perfect residue field, `B`
  finite over `R`, `C` étale over `B`, and `𝔔` a prime of `C` over a maximal ideal `M` of `B`. The primitive
  idempotent `e` at `M` gives the local factor `L = B ⧸ (1 - e)` (henselian, `henselianLocalRing_of_finite`;
  separably closed residue field). There is a ring map `ψ : C → L` under `B` with `ψ⁻¹(M L) = 𝔔`: embed `κ(𝔔)` into
  `κ(L)` over `κ(M)` (`κ(𝔔)/κ(M)` is separable for étale `C`, Mathlib), lift the resulting residue point of
  `L ⊗_B C` to a section, and restrict to `C`.

This is the local (pointed) refinement on the strict henselization, the first half of L2: étale neighbourhoods of a
point of a finite algebra over a base are dominated, on the local factor of the point, by the strict henselization of
the base.
-/

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open Polynomial IsLocalRing TensorProduct


variable {R : Type*} [CommRing R] [HenselianLocalRing R]

/-- **Hensel lifting of standard étale points, with the residue recorded.** -/
theorem StandardEtalePair.exists_hasMap_residue (P : StandardEtalePair R)
    (y : ResidueField R) (hy : P.HasMap y) : ∃ x : R, P.HasMap x ∧ residue R x = y := by
  have hev : ∀ (a : R) (q : R[X]), aeval (residue R a) q = residue R (eval a q) := fun a q =>
    aeval_algebraMap_apply_eq_algebraMap_eval (A := ResidueField R) a q
  have hU : ∀ r : R, IsUnit (residue R r) → IsUnit r := fun r h =>
    (residue_ne_zero_iff_isUnit r).mp h.ne_zero
  have hself : ∀ (a : R) (q : R[X]), aeval a q = eval a q := fun a q => by
    rw [aeval_def, Algebra.algebraMap_self, eval₂_id]
  obtain ⟨a₀, rfl⟩ := residue_surjective y
  have h0 : eval a₀ P.f ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, ← hev]; exact hy.1
  have h1 : IsUnit (eval a₀ (derivative P.f)) := by
    have := hy.isUnit_derivative_f
    rw [hev] at this
    exact hU _ this
  obtain ⟨a, ha, haa₀⟩ := HenselianLocalRing.is_henselian P.f P.monic_f a₀ h0 h1
  have e : residue R a = residue R a₀ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact haa₀
  refine ⟨a, ⟨(hself a P.f).trans ha, ?_⟩, e⟩
  have hu := hy.2
  rw [← e, hev] at hu
  rw [hself]
  exact hU _ hu

set_option maxHeartbeats 1000000 in
/-- **Étale algebras over a henselian local ring: every residue-field point lifts to a section.** -/
theorem Algebra.Etale.exists_algHom_residue {S : Type*} [CommRing S] [Algebra R S]
    [Algebra.Etale R S] (φ : S →ₐ[R] ResidueField R) :
    ∃ s : S →ₐ[R] R, (IsScalarTower.toAlgHom R R (ResidueField R)).comp s = φ := by
  let Q := RingHom.ker φ.toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨f, hfQ, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) Q
  have hfu : IsUnit (φ f) := by
    rw [isUnit_iff_ne_zero]
    exact fun h => hfQ h
  let φf : Localization.Away f →ₐ[R] ResidueField R :=
    { IsLocalization.Away.lift f hfu with
      commutes' := fun r => by
        change (IsLocalization.Away.lift f hfu) (algebraMap R (Localization.Away f) r) = _
        rw [IsScalarTower.algebraMap_apply R S (Localization.Away f), IsLocalization.Away.lift_eq]
        exact φ.commutes r }
  have hφf : φf.comp (IsScalarTower.toAlgHom R S (Localization.Away f)) = φ := AlgHom.ext fun s => by
    change IsLocalization.Away.lift f hfu (algebraMap S (Localization.Away f) s) = φ s
    exact IsLocalization.Away.lift_eq f hfu s
  obtain ⟨P⟩ := hst.nonempty_standardEtalePresentation
  obtain ⟨x, hx, hxr⟩ := StandardEtalePair.exists_hasMap_residue P.P _ (P.hasMap.map φf)
  refine ⟨((P.P.lift x hx).comp P.equivRing.toAlgHom).comp (IsScalarTower.toAlgHom R S (Localization.Away f)), ?_⟩
  have h2 : (IsScalarTower.toAlgHom R R (ResidueField R)).comp (P.P.lift x hx) =
      φf.comp (P.equivRing.symm : P.P.Ring →ₐ[R] Localization.Away f) := by
    apply StandardEtalePair.hom_ext
    rw [AlgHom.comp_apply, AlgHom.comp_apply, StandardEtalePair.lift_X]
    change residue R x = φf (P.equivRing.symm P.P.X)
    rw [StandardEtalePresentation.equivRing_symm_X]
    exact hxr
  rw [← hφf]
  refine AlgHom.ext fun s => ?_
  have := congrArg (fun g : P.P.Ring →ₐ[R] ResidueField R =>
    g (P.equivRing (algebraMap S (Localization.Away f) s))) h2
  simpa using this


set_option maxHeartbeats 4000000 in
/-- **Local sections of étale algebras over a finite algebra on a strictly henselian base.** -/
theorem exists_local_section_of_finite {R : Type} [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (ResidueField R)] [PerfectField (ResidueField R)]
    (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B] (C : Type) [CommRing C] [Algebra B C]
    [Algebra.Etale B C] (𝔔 : Ideal C) [𝔔.IsPrime] (hM : (𝔔.comap (algebraMap B C)).IsMaximal) :
    ∃ e : B, IsIdempotentElem e ∧ e ∉ 𝔔.comap (algebraMap B C) ∧
      (∀ M' : Ideal B, M'.IsMaximal → M' ≠ 𝔔.comap (algebraMap B C) → e ∈ M') ∧
      ∃ ψ : C →+* B ⧸ Ideal.span {1 - e},
        ψ.comp (algebraMap B C) = Ideal.Quotient.mk _ ∧
        ∀ c : C, ψ c ∈ (𝔔.comap (algebraMap B C)).map (Ideal.Quotient.mk (Ideal.span {1 - e})) ↔ c ∈ 𝔔 := by
  set M := 𝔔.comap (algebraMap B C) with hMdef
  obtain ⟨e, he, heM, heO⟩ := exists_primitive_idempotent R M
  let L := B ⧸ Ideal.span {1 - e}
  have : IsLocalRing L := isLocalRing_quotient_one_sub he M heM heO
  have : Module.Finite R L := finite_quotient B _
  have : HenselianLocalRing L := henselianLocalRing_of_finite (R := R) L
  have : IsSepClosed (ResidueField L) := isSepClosed_residueField_of_finite (R := R) L
  let mk := Ideal.Quotient.mk (Ideal.span {1 - e})
  -- the maximal ideal of `L`
  have hmax : (maximalIdeal L).comap mk = M := by
    have hN : ((maximalIdeal L).comap mk).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective mk Ideal.Quotient.mk_surjective
    have h1e : 1 - e ∈ (maximalIdeal L).comap mk := by
      change mk (1 - e) ∈ maximalIdeal L
      have h0 : mk (1 - e) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
      rw [h0]
      exact (maximalIdeal L).zero_mem
    by_contra hne
    have he' := heO _ hN hne
    have h1 : (1 : B) ∈ (maximalIdeal L).comap mk := by
      have := ((maximalIdeal L).comap mk).add_mem he' h1e
      rwa [add_sub_cancel] at this
    exact hN.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hmapM : M.map mk = maximalIdeal L := by
    rw [← hmax, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  -- the residue maps
  let ρ : B →+* ResidueField L := (residue L).comp mk
  have hρM : ∀ b, ρ b = 0 ↔ b ∈ M := by
    intro b
    rw [← hmax]
    exact residue_eq_zero_iff (mk b)
  let ιM : M.ResidueField →+* ResidueField L := Ideal.ResidueField.lift M ρ
    (fun b hb => (hρM b).2 hb)
    (fun b hb => by
      change IsUnit (ρ b)
      exact isUnit_iff_ne_zero.2 (fun h => hb ((hρM b).1 h)))
  have : 𝔔.LiesOver M := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver M 𝔔
  have : Algebra.IsSeparable M.ResidueField 𝔔.ResidueField := inferInstance
  let _ : Algebra M.ResidueField (ResidueField L) := ιM.toAlgebra
  let σ : 𝔔.ResidueField →ₐ[M.ResidueField] ResidueField L := IsSepClosed.lift
  let φC : C →+* ResidueField L := σ.toRingHom.comp (algebraMap C 𝔔.ResidueField)
  have hφC : ∀ b : B, φC (algebraMap B C b) = ρ b := by
    intro b
    change σ (algebraMap C 𝔔.ResidueField (algebraMap B C b)) = ρ b
    rw [← IsScalarTower.algebraMap_apply B C 𝔔.ResidueField,
      IsScalarTower.algebraMap_apply B M.ResidueField 𝔔.ResidueField, AlgHom.commutes]
    exact Ideal.ResidueField.lift_algebraMap M ρ _ _ b
  -- the residue point of `L ⊗_B C` and its section
  let S := L ⊗[B] C
  have : Algebra.Etale L S := inferInstance
  let _ : Algebra B (ResidueField L) := ρ.toAlgebra
  have : IsScalarTower B L (ResidueField L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let gC : C →ₐ[B] ResidueField L := { φC with commutes' := fun b => hφC b }
  let φ : S →ₐ[L] ResidueField L :=
    Algebra.TensorProduct.lift (Algebra.ofId L (ResidueField L)) gC (fun _ _ => Commute.all _ _)
  obtain ⟨s, hs⟩ := Algebra.Etale.exists_algHom_residue (R := L) φ
  let incl : C →ₐ[B] S := Algebra.TensorProduct.includeRight
  let ψ : C →+* L := s.toRingHom.comp incl.toRingHom
  have hψres : ∀ c : C, residue L (ψ c) = φC c := by
    intro c
    have := congrArg (fun g : S →ₐ[L] ResidueField L => g (incl c)) hs
    simp only [AlgHom.comp_apply] at this
    change algebraMap L (ResidueField L) (s (incl c)) = φC c
    refine Eq.trans this ?_
    change φ ((1 : L) ⊗ₜ[B] c) = φC c
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  refine ⟨e, he, heM, heO, ψ, ?_, ?_⟩
  · ext b
    change s (incl (algebraMap B C b)) = mk b
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply B L S, AlgHom.commutes]
    rfl
  · intro c
    rw [hmapM, ← residue_eq_zero_iff, hψres]
    change σ (algebraMap C 𝔔.ResidueField c) = 0 ↔ c ∈ 𝔔
    rw [map_eq_zero_iff σ σ.toRingHom.injective]
    exact Ideal.algebraMap_residueField_eq_zero
end StableAdams.EtaleHomotopyType.ConstructibleEffacement
