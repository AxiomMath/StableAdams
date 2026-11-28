module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Sections of étale algebras over henselian local rings

Let `R` be a henselian local ring with residue field `k`.

* `StandardEtalePair.exists_hasMap_of_henselian`: for a standard étale pair `P` over `R`, a point
  `y ∈ k` with `P.HasMap y` lifts to some `x ∈ R` with `P.HasMap x` (Hensel's lemma; `f'(y)` is a
  unit since `P` is standard étale).
* `Algebra.Etale.exists_algHom_of_henselian`: an étale `R`-algebra `S` with an `R`-algebra map
  `S → k` has an `R`-algebra map `S → R`. The proof passes to a standard étale localization `S_f`
  at the kernel (Stacks 00UE, `Algebra.IsEtaleAt.exists_isStandardEtale`) and applies the first
  point.

No separable closedness is used here; it enters only in producing the `k`-point.
-/

open Polynomial IsLocalRing

namespace StableAdams.EtaleHomotopyType

variable {R : Type*} [CommRing R] [HenselianLocalRing R]

/-- **Hensel lifting of standard étale points.** -/
theorem StandardEtalePair.exists_hasMap_of_henselian (P : StandardEtalePair R)
    (y : ResidueField R) (hy : P.HasMap y) : ∃ x : R, P.HasMap x := by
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
  refine ⟨a, (hself a P.f).trans ha, ?_⟩
  have e : residue R a = residue R a₀ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact haa₀
  have hu := hy.2
  rw [← e, hev] at hu
  rw [hself]
  exact hU _ hu

/-- **Étale algebras over a henselian local ring with a residue-field point have a section.** -/
theorem Algebra.Etale.exists_algHom_of_henselian {S : Type*} [CommRing S] [Algebra R S]
    [Algebra.Etale R S] (φ : S →ₐ[R] ResidueField R) : Nonempty (S →ₐ[R] R) := by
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
  obtain ⟨P⟩ := hst.nonempty_standardEtalePresentation
  obtain ⟨x, hx⟩ := StableAdams.EtaleHomotopyType.StandardEtalePair.exists_hasMap_of_henselian P.P _ (P.hasMap.map φf)
  exact ⟨((P.P.lift x hx).comp P.equivRing.toAlgHom).comp
    (IsScalarTower.toAlgHom R S (Localization.Away f))⟩

end StableAdams.EtaleHomotopyType
