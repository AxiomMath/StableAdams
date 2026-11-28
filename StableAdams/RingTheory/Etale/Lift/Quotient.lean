/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Unramified.LocalStructure

@[expose] public section

/-!
# Lifting étale algebras along quotients, Zariski-locally

**`exists_etale_lift_quotient`**: let `E` be an étale `R ⧸ I`-algebra and `Q` a prime of `E`. There are an étale
`R`-algebra `R'`, a ring map `ψ : E → R' ⧸ I R'` compatible with `R → R ⧸ I`, and a prime `Q'` of `R'` containing
`I R'` with `ψ⁻¹(Q' ⧸ I R') = Q`.

Proof: `E_f` is standard étale over `R ⧸ I` for some `f ∉ Q` (Mathlib `Algebra.IsEtaleAt.exists_isStandardEtale`),
with pair `(f̄, ḡ)` and `f̄' p̄₁ + f̄ p̄₂ = ḡ^n`. Lift `f̄` to a monic `F`, `ḡ, p̄₁, p̄₂` to `G, p₁, p₂`, and put
`u = F' p₁ + F p₂`. Then `(F, G u)` is a standard étale pair over `R` (`F'(p₁G) + F(p₂G) = Gu`), `R'` its ring. `ψ`
sends `X` to the class of `X` (`f̄(X) = 0`, `ḡ(X)` divides the unit `(Gu)(X)`). The map `φ : R' → E_f`, `X ↦ x`, kills
`I R'` (`ū(x) = ḡ(x)^n` is a unit), and `φ̄ ∘ ψ` is the localization map (uniqueness of maps out of a standard étale
algebra), which identifies the primes.

This is the lifting needed to realize étale neighbourhoods of a closed stratum `Spec(ℂ[x] ⧸ (δ))` by étale
neighbourhoods of `ℂ^m`.
-/

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open Polynomial

variable {R : Type} [CommRing R] (I : Ideal R) {E : Type} [CommRing E] [Algebra (R ⧸ I) E]
  [Algebra.Etale (R ⧸ I) E]

/-- An étale algebra is standard étale after inverting some element outside any given prime. -/
theorem exists_isStandardEtale_away (Q : Ideal E) [Q.IsPrime] : ∃ f : E, f ∉ Q ∧ Algebra.IsStandardEtale (R ⧸ I) (Localization.Away f) := by
  have : Algebra.FormallyEtale (R ⧸ I) (Localization.AtPrime Q) :=
    Algebra.FormallyEtale.comp (R ⧸ I) E (Localization.AtPrime Q)
  exact Algebra.IsEtaleAt.exists_isStandardEtale Q

/-- A monic polynomial over `R ⧸ I` lifts to a monic polynomial over `R`. -/
theorem exists_monic_lift_quotient (p : (R ⧸ I)[X]) (hp : p.Monic) : ∃ F : R[X], F.map (Ideal.Quotient.mk I) = p ∧ F.Monic := by
  obtain ⟨F, h1, -, h3⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_set_range p).2 (map_surjective _ Ideal.Quotient.mk_surjective p)) hp
  exact ⟨F, h1, h3⟩

/-- **Étale algebras lift along quotients, Zariski-locally.** For an étale `R ⧸ I`-algebra `E` and a prime `Q` of `E`,
there are an étale `R`-algebra `R'`, a ring map `ψ : E → R' ⧸ I R'` over `R ⧸ I`, and a prime `Q'` of `R'` containing
`I R'` whose image pulls back to `Q` along `ψ`. -/
theorem exists_etale_lift_quotient (Q : Ideal E) [Q.IsPrime] :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R')
      (ψ : E →+* R' ⧸ I.map (algebraMap R R')) (Q' : Ideal R') (_ : Q'.IsPrime),
      I.map (algebraMap R R') ≤ Q' ∧ (Q'.map (Ideal.Quotient.mk _)).comap ψ = Q ∧
      ∀ r : R, ψ (algebraMap (R ⧸ I) E (Ideal.Quotient.mk I r)) =
        Ideal.Quotient.mk _ (algebraMap R R' r) := by
  obtain ⟨f, hfQ, hst⟩ := exists_isStandardEtale_away I Q
  let Ef := Localization.Away f
  obtain ⟨Pb⟩ := hst.nonempty_standardEtalePresentation
  obtain ⟨F, hF, hFm⟩ := exists_monic_lift_quotient I Pb.f Pb.monic_f
  obtain ⟨G, hG⟩ := map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective Pb.g
  obtain ⟨p₁b, p₂b, n, hc⟩ := Pb.cond
  obtain ⟨p₁, hp₁⟩ := map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective p₁b
  obtain ⟨p₂, hp₂⟩ := map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective p₂b
  let u := derivative F * p₁ + F * p₂
  let P : StandardEtalePair R := ⟨F, hFm, G * u, ⟨p₁ * G, p₂ * G, 1, by ring⟩⟩
  let R' := P.Ring
  let J := I.map (algebraMap R R')
  let q : R ⧸ I →+* R' ⧸ J := Ideal.quotientMap J (algebraMap R R') Ideal.le_comap_map
  let _ : Algebra (R ⧸ I) (R' ⧸ J) := q.toAlgebra
  let xb : R' ⧸ J := Ideal.Quotient.mk J P.X
  have key : ∀ H : R[X], aeval xb (H.map (Ideal.Quotient.mk I)) = Ideal.Quotient.mk J (aeval P.X H) := by
    intro H
    rw [aeval_def, eval₂_map, aeval_def, hom_eval₂]
    have hc : (algebraMap (R ⧸ I) (R' ⧸ J)).comp (Ideal.Quotient.mk I) =
        (Ideal.Quotient.mk J).comp (algebraMap R R') := by
      ext r
      rfl
    rw [hc]
  have hxbar : Pb.P.HasMap xb := by
    refine ⟨?_, ?_⟩
    · rw [← hF, key, P.hasMap_X.1, map_zero]
    · rw [← hG, key]
      have h2 : IsUnit (aeval P.X (G * u)) := P.hasMap_X.2
      rw [map_mul] at h2
      exact (isUnit_of_mul_isUnit_left h2).map _
  let ψ₀ := Pb.P.lift xb hxbar
  let ψ : E →+* R' ⧸ J := (ψ₀ : _ →+* _).comp (Pb.equivRing.toRingEquiv.toRingHom.comp (algebraMap E Ef))
  -- the map `R' → E_f`
  let _ : Algebra R Ef := ((algebraMap (R ⧸ I) Ef).comp (Ideal.Quotient.mk I)).toAlgebra
  have : IsScalarTower R (R ⧸ I) Ef := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hmapE : ∀ H : R[X], aeval Pb.x H = aeval Pb.x (H.map (Ideal.Quotient.mk I)) := fun H =>
    (aeval_map_algebraMap (R ⧸ I) Pb.x H).symm
  have hx : P.HasMap Pb.x := by
    refine ⟨?_, ?_⟩
    · change aeval Pb.x F = 0
      rw [hmapE, hF]
      exact Pb.hasMap.1
    · change IsUnit (aeval Pb.x (G * u))
      rw [hmapE, Polynomial.map_mul, map_mul, hG]
      have hu : aeval Pb.x (u.map (Ideal.Quotient.mk I)) = aeval Pb.x Pb.g ^ n := by
        have e := congrArg (aeval Pb.x) hc
        simp only [map_add, map_mul, map_pow, Pb.hasMap.1, zero_mul, add_zero] at e
        simp only [u, Polynomial.map_add, Polynomial.map_mul, map_add, map_mul, hF, hp₁, hp₂,
          Pb.hasMap.1, zero_mul, add_zero]
        rw [← derivative_map, hF]
        exact e
      rw [hu]
      exact Pb.hasMap.2.mul (Pb.hasMap.2.pow n)
  let φ := P.lift Pb.x hx
  have hfdisj : Disjoint (Submonoid.powers f : Set E) Q :=
    (Ideal.disjoint_powers_iff_notMem f (Ideal.IsPrime.isRadical ‹_›)).2 hfQ
  have hQf := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) Ef Q ‹_› hfdisj
  let QEf := Q.map (algebraMap E Ef)
  have hJ : J ≤ RingHom.ker (φ : R' →+* Ef) := by
    rw [Ideal.map_le_iff_le_comap]
    intro i hi
    change φ (algebraMap R R' i) = 0
    rw [AlgHom.commutes]
    change algebraMap (R ⧸ I) Ef (Ideal.Quotient.mk I i) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hi, map_zero]
  let φbar : R' ⧸ J →+* Ef := Ideal.Quotient.lift J φ (fun a ha => hJ ha)
  have hcomp : ∀ e : E, φbar (ψ e) = algebraMap E Ef e := by
    let φa : R' ⧸ J →ₐ[R ⧸ I] Ef :=
      { φbar with
        commutes' := fun r => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
          change φ (algebraMap R R' r) = _
          rw [AlgHom.commutes]
          rfl }
    have hext : φa.comp ψ₀ = (Pb.equivRing.symm : Pb.Ring →ₐ[R ⧸ I] Ef) := by
      apply StandardEtalePair.hom_ext
      change φbar (ψ₀ Pb.X) = Pb.equivRing.symm Pb.X
      rw [StandardEtalePair.lift_X, StandardEtalePresentation.equivRing_symm_X]
      exact P.lift_X Pb.x hx
    intro e
    have := congrArg (fun g : Pb.Ring →ₐ[R ⧸ I] Ef => g (Pb.equivRing (algebraMap E Ef e))) hext
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at this
    exact this
  refine ⟨R', inferInstance, inferInstance, inferInstance, ψ, QEf.comap (φ : R' →+* Ef), Ideal.comap_isPrime _ _,
    ?_, ?_, ?_⟩
  · intro a ha
    change φ a ∈ QEf
    rw [show φ a = 0 from hJ ha]
    exact QEf.zero_mem
  · have h1 : (QEf.comap (φ : R' →+* Ef)).map (Ideal.Quotient.mk J) = QEf.comap φbar := by
      have : QEf.comap (φ : R' →+* Ef) = (QEf.comap φbar).comap (Ideal.Quotient.mk J) := rfl
      rw [this, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    rw [h1, Ideal.comap_comap]
    have h2 : φbar.comp ψ = algebraMap E Ef := RingHom.ext hcomp
    rw [h2]
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) Ef ‹_› hfdisj
  · intro r
    change ψ₀ (Pb.equivRing (algebraMap E Ef (algebraMap (R ⧸ I) E (Ideal.Quotient.mk I r)))) = _
    rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes, AlgHom.commutes]
    rfl

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
