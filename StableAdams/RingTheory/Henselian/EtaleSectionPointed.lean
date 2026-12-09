/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Point-compatible sections of étale algebras over henselian local rings

Let `R` be a henselian local ring with residue field `k`. The existing
`Algebra.Etale.exists_algHom_of_henselian` gives an `R`-algebra map `S → R` for an étale `S` with a `k`-point, but
does not record its reduction. Here the section is chosen to reduce to the given point.

* `StandardEtalePair.exists_hasMap_residue_of_henselian`: Hensel lifting of a point `y ∈ k` of a standard étale
  pair, with the lift reducing to `y`;
* **`Algebra.Etale.exists_algHom_lift_of_henselian`**: for `S` étale over `R` and `φ : S →ₐ[R] k`, there is
  `ψ : S →ₐ[R] R` with `residue ∘ ψ = φ`.
-/

noncomputable section

open Polynomial IsLocalRing

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {R : Type*} [CommRing R] [HenselianLocalRing R]

/-- **Hensel lifting of standard étale points, compatibly with the residue point.** -/
theorem StandardEtalePair.exists_hasMap_residue_of_henselian (P : StandardEtalePair R)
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

/-- **Étale algebras over a henselian local ring: sections reducing to a given residue point.** -/
theorem Algebra.Etale.exists_algHom_lift_of_henselian {S : Type*} [CommRing S] [Algebra R S]
    [Algebra.Etale R S] (φ : S →ₐ[R] ResidueField R) :
    ∃ ψ : S →ₐ[R] R, (IsScalarTower.toAlgHom R R (ResidueField R)).comp ψ = φ := by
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
  have hφf : φf.comp (IsScalarTower.toAlgHom R S (Localization.Away f)) = φ := by
    ext s
    change IsLocalization.Away.lift f hfu (algebraMap S (Localization.Away f) s) = φ s
    rw [IsLocalization.Away.lift_eq]
    rfl
  obtain ⟨P⟩ := hst.nonempty_standardEtalePresentation
  obtain ⟨x, hx, hxr⟩ := StandardEtalePair.exists_hasMap_residue_of_henselian P.P _ (P.hasMap.map φf)
  refine ⟨((P.P.lift x hx).comp P.equivRing.toAlgHom).comp
    (IsScalarTower.toAlgHom R S (Localization.Away f)), ?_⟩
  rw [← hφf, ← AlgHom.comp_assoc]
  congr 1
  apply P.hom_ext
  change residue R (P.P.lift x hx (P.equivRing P.x)) = φf P.x
  rw [StandardEtalePresentation.equivRing_x, StandardEtalePair.lift_X, hxr]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
