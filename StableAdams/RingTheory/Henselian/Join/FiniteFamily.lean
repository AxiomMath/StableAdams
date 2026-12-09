module

public import StableAdams.RingTheory.Henselian.Join.EtaleImage
public import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.Henselian.Join.LocalIntegralDichotomy
import StableAdams.RingTheory.Henselian.Join.StrictlyHenselianContractedPrime
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# HS 6.4 at the join level

`hs64_join`: for a nonempty finite family of henselian local subrings `Hᵢ ⊆ Ω`, each a union of
images of étale algebras over a normal domain `A` (e.g. embedded henselizations or strict
henselizations), the join `D = ⨆ Hᵢ` is a henselian local ring, again a union of étale images,
and either its residue field is separably closed, or for some `i` the map `Hᵢ → D` is local and
`D` is integral over `Hᵢ` (so the residue field of `D` is algebraic over that of `Hᵢ`).
-/

namespace StableAdams.HenselianJoin

open Polynomial IsLocalRing

universe u

attribute [local instance] Classical.propDecidable

/-- An algebraic extension of a separably closed field is separably closed. -/
theorem isSepClosed_of_isAlgebraic (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsSepClosed K] : IsSepClosed L := by
  refine IsSepClosed.of_exists_root _ fun p hpm hpi hps => ?_
  let M := AlgebraicClosure L
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero M p (degree_pos_of_irreducible hpi).ne'
  haveI : Algebra.IsAlgebraic K M := Algebra.IsAlgebraic.trans K L M
  haveI : IsPurelyInseparable K M := inferInstance
  haveI : IsPurelyInseparable L M := IsPurelyInseparable.tower_top K L M
  have hsep : IsSeparable L α := hps.of_dvd (minpoly.dvd L α hα)
  obtain ⟨y, hy⟩ := IsPurelyInseparable.inseparable L α hsep
  refine ⟨y, ?_⟩
  apply (algebraMap L M).injective
  rw [map_zero, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hy, hα]

/-- Integral residue extensions of separably closed residue fields are separably closed. -/
theorem isSepClosed_of_residueField_map_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f]
    (hf : (ResidueField.map f).IsIntegral) [IsSepClosed (ResidueField R)] :
    IsSepClosed (ResidueField S) := by
  letI := (ResidueField.map f).toAlgebra
  haveI : Algebra.IsIntegral (ResidueField R) (ResidueField S) := ⟨hf⟩
  exact isSepClosed_of_isAlgebraic (ResidueField R) (ResidueField S)

variable {Ω : Type u} [Field Ω]

/-- Transitivity of integrality for subrings of a field. -/
theorem isIntegral_trans_subring {S T : Subring Ω} (hST : S ≤ T) (hT : ∀ y ∈ T, IsIntegral S y)
    {x : Ω} (hx : IsIntegral T x) : IsIntegral S x := by
  letI : Algebra S T := (Subring.inclusion hST).toAlgebra
  haveI : IsScalarTower S T Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral S T := ⟨fun y => by
    obtain ⟨p, hpm, hp⟩ := hT y y.2
    refine ⟨p, hpm, Subtype.val_injective ?_⟩
    have := Polynomial.hom_eval₂ p (algebraMap S T) T.subtype y
    rw [ZeroMemClass.coe_zero]
    change T.subtype _ = 0
    rw [this]; exact hp⟩
  exact isIntegral_trans x hx

variable [IsAlgClosed Ω] {A : Subring Ω} [IsDomain A] [IsIntegrallyClosed A]

/-- The property proved by induction in `hs64_join`. -/
def HS64 (A : Subring Ω) (s : Finset (Subring Ω)) (D : Subring Ω) : Prop :=
  ∃ hD : HenselianLocalRing D, IndEtImg A D ∧
    (letI := hD; IsSepClosed (ResidueField D) ∨
      ∃ H ∈ s, ∃ hle : H ≤ D, (∀ x ∈ D, IsIntegral H x) ∧ IsLocalHom (Subring.inclusion hle))

/-- The inductive step: adjoin one more factor. -/
theorem HS64.sup {s : Finset (Subring Ω)} {D H : Subring Ω} [HenselianLocalRing H]
    (eH : IndEtImg A H) (hD : HS64 A s D) : HS64 A (insert H s) (H ⊔ D) := by
  obtain ⟨hDh, eD, hcase⟩ := hD
  haveI := hDh
  haveI := eH.isIntegrallyClosed
  haveI := eD.isIntegrallyClosed
  have hl₁ := eH.le_locAt
  have hl₂ := eD.le_locAt
  refine ⟨henselianLocalRing_join_of_indEtImg eH eD, eH.sup eD, ?_⟩
  letI := join_isLocalRing_of_henselian A H D eH.le eD.le hl₁ hl₂
  by_cases h₁₂ : contrPrime H eH.le ≤ contrPrime D eD.le
  · -- `H → H ⊔ D` local and integral
    right
    refine ⟨H, Finset.mem_insert_self _ _, le_sup_left,
      join_isIntegral_of_le A H D eH.le eD.le hl₁ hl₂ h₁₂, ?_⟩
    exact join_isLocalHom_of_le A H D eH.le eD.le hl₁ hl₂ h₁₂
  by_cases h₂₁ : contrPrime D eD.le ≤ contrPrime H eH.le
  · -- `D → H ⊔ D` local and integral
    have hD' : H ⊔ D ≤ locAt (intClosure A) (contrPrime D eD.le) :=
      sup_le (hl₁.trans (locAt_anti _ h₂₁)) hl₂
    have hint : ∀ x ∈ H ⊔ D, IsIntegral D x := fun x hx =>
      isIntegral_of_mem_locAt D eD.le (hD' hx)
    haveI hloc : IsLocalHom (Subring.inclusion (le_sup_right : D ≤ H ⊔ D)) :=
      (inclusion_isIntegral _ hint).isLocalHom (Subring.inclusion_injective _)
    rcases hcase with hsep | ⟨H', hH', hle, hint', hloc'⟩
    · left
      haveI := hsep
      exact isSepClosed_of_residueField_map_isIntegral (Subring.inclusion (le_sup_right : D ≤ H ⊔ D))
        (residueField_map_isIntegral _ (inclusion_isIntegral _ hint))
    · right
      refine ⟨H', Finset.mem_insert_of_mem hH', hle.trans le_sup_right,
        fun x hx => isIntegral_trans_subring hle hint' (hint x hx), ?_⟩
      have : Subring.inclusion (hle.trans le_sup_right) =
          (Subring.inclusion (le_sup_right : D ≤ H ⊔ D)).comp (Subring.inclusion hle) := by
        ext; rfl
      rw [this]
      haveI := hloc'
      exact RingHom.isLocalHom_comp _ _
  · left
    exact isSepClosed_residueField_join_of_contrPrime A H D eH.le eD.le hl₁ hl₂ h₁₂ h₂₁

/-- **HS 6.4 at the join level.** -/
theorem hs64_join (s : Finset (Subring Ω)) (hs : s.Nonempty)
    (hH : ∀ H ∈ s, HenselianLocalRing H) (he : ∀ H ∈ s, IndEtImg A H) :
    HS64 A s (s.sup id) := by
  revert hH he
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro hH he
    rw [Finset.sup_singleton, id]
    haveI := hH a (Finset.mem_singleton_self a)
    refine ⟨inferInstance, he a (Finset.mem_singleton_self a), Or.inr ⟨a,
      Finset.mem_singleton_self a, le_rfl, fun x hx => ?_, ?_⟩⟩
    · exact isIntegral_algebraMap (x := (⟨x, hx⟩ : a))
    · exact ⟨fun x hx => by
        have : Subring.inclusion (le_refl a) x = x := rfl
        rwa [this] at hx⟩
  | cons a s ha hs ih =>
    intro hH he
    rw [Finset.sup_cons, id]
    haveI := hH a (Finset.mem_cons_self a s)
    have := (ih (fun H hH' => hH H (Finset.mem_cons_of_mem hH'))
      (fun H hH' => he H (Finset.mem_cons_of_mem hH'))).sup (he a (Finset.mem_cons_self a s))
    rwa [Finset.cons_eq_insert]

end StableAdams.HenselianJoin
