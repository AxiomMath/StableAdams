module

public import Mathlib.RingTheory.Etale.Basic
public import StableAdams.RingTheory.Henselian.Join.HenselianLocalRing
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.RingTheory.Henselian.Join.IntegrallyClosed
import StableAdams.RingTheory.Henselian.Join.TensorProduct.Image
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Images of étale algebras: a join-stable form of ind-étaleness

`IndEtImg A H`: every finite subset of `H ⊆ Ω` lies in the image of an `A`-algebra map
`E → Ω` from an étale `A`-algebra `E`, with image inside `H`.  Ind-étale subrings
(`IndEtaleIn`) satisfy it, and unlike `IndEtaleIn` it is visibly stable under joins
(`IndEtImg.sup`, via `E₁ ⊗[A] E₂`).  Everything the join theorems need holds under it:
`H ⊆ Ā_{p̄}` by Zariski's main theorem (`IndEtImg.le_locAt`) and normality over a normal domain
(`IndEtImg.isIntegrallyClosed`).
-/

namespace StableAdams.HenselianJoin

open Polynomial IsLocalRing
open scoped TensorProduct

universe u

variable {Ω : Type u} [Field Ω] {A : Subring Ω}

/-- `H` is a union of images of étale `A`-algebras. -/
def IndEtImg (A H : Subring Ω) : Prop :=
  ∀ s : Finset Ω, (s : Set Ω) ⊆ H → ∃ (E : Type u) (_ : CommRing E) (_ : Algebra A E)
    (_ : Algebra.Etale A E) (ψ : E →ₐ[A] Ω), (s : Set Ω) ⊆ ψ.range ∧ (ψ.range : Set Ω) ⊆ H

theorem IndEtImg.le {H : Subring Ω} (e : IndEtImg A H) : A ≤ H := by
  intro a ha
  obtain ⟨E, _, _, _, ψ, -, hψ⟩ := e ∅ (by simp)
  exact hψ ⟨algebraMap A E ⟨a, ha⟩, ψ.commutes ⟨a, ha⟩⟩

/-- Sets inside a subring containing `A` contain the subring-sup of two subalgebras in it. -/
theorem sup_subset_of_subset {H : Subring Ω} {S T : Subalgebra A Ω} (hS : (S : Set Ω) ⊆ H)
    (hT : (T : Set Ω) ⊆ H) : ((S ⊔ T : Subalgebra A Ω) : Set Ω) ⊆ H := by
  intro x hx
  have : x ∈ (S ⊔ T).toSubring := hx
  rw [Subalgebra.toSubring_sup'] at this
  exact (sup_le (show S.toSubring ≤ H from hS) (show T.toSubring ≤ H from hT)) this

/-- **Merging** two étale images inside the same subring. -/
theorem merge_etale_images {E₁ E₂ : Type u} [CommRing E₁] [CommRing E₂] [Algebra A E₁]
    [Algebra A E₂] [Algebra.Etale A E₁] [Algebra.Etale A E₂] (ψ₁ : E₁ →ₐ[A] Ω)
    (ψ₂ : E₂ →ₐ[A] Ω) :
    Algebra.Etale A (E₁ ⊗[A] E₂) ∧
      (Algebra.TensorProduct.productMap ψ₁ ψ₂).range = ψ₁.range ⊔ ψ₂.range := by
  refine ⟨?_, Algebra.TensorProduct.productMap_range ψ₁ ψ₂⟩
  have : Algebra.Etale E₁ (E₁ ⊗[A] E₂) := Algebra.Etale.baseChange A E₂ E₁
  exact Algebra.Etale.comp A E₁ (E₁ ⊗[A] E₂)

/-- Elements of the join of two `IndEtImg` subrings lie in a sum of two étale images. -/
theorem IndEtImg.exists_of_mem_sup {H₁ H₂ : Subring Ω} (h₁ : IndEtImg A H₁) (h₂ : IndEtImg A H₂)
    {x : Ω} (hx : x ∈ H₁ ⊔ H₂) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra A E) (_ : Algebra.Etale A E) (ψ : E →ₐ[A] Ω),
      x ∈ ψ.range ∧ (ψ.range : Set Ω) ⊆ ((H₁ ⊔ H₂ : Subring Ω) : Set Ω) := by
  classical
  rw [← Subring.closure_eq H₁, ← Subring.closure_eq H₂, ← Subring.closure_union] at hx
  -- `P x`: `x` lies in an étale image inside `H₁ ⊔ H₂`
  let P : Ω → Prop := fun x => ∃ (E : Type u) (_ : CommRing E) (_ : Algebra A E)
    (_ : Algebra.Etale A E) (ψ : E →ₐ[A] Ω), x ∈ ψ.range ∧ (ψ.range : Set Ω) ⊆ ((H₁ ⊔ H₂ : Subring Ω) : Set Ω)
  have hbase : ∀ {H : Subring Ω}, IndEtImg A H → H ≤ H₁ ⊔ H₂ → ∀ x ∈ H, P x := by
    intro H hH hle x hx
    obtain ⟨E, _, _, _, ψ, hxψ, hψ⟩ := hH {x} (by simpa using hx)
    exact ⟨E, _, _, inferInstance, ψ, hxψ (by simp), fun z hz => hle (hψ hz)⟩
  have hmerge : ∀ {x y : Ω}, P x → P y → ∃ (E : Type u) (_ : CommRing E) (_ : Algebra A E)
      (_ : Algebra.Etale A E) (ψ : E →ₐ[A] Ω), x ∈ ψ.range ∧ y ∈ ψ.range ∧
        (ψ.range : Set Ω) ⊆ ((H₁ ⊔ H₂ : Subring Ω) : Set Ω) := by
    rintro x y ⟨E₁, _, _, _, ψ₁, hx, h₁⟩ ⟨E₂, _, _, _, ψ₂, hy, h₂⟩
    obtain ⟨he, hr⟩ := merge_etale_images ψ₁ ψ₂
    refine ⟨E₁ ⊗[A] E₂, inferInstance, inferInstance, he,
      Algebra.TensorProduct.productMap ψ₁ ψ₂, ?_, ?_, ?_⟩
    · rw [hr]; exact Algebra.mem_sup_left hx
    · rw [hr]; exact Algebra.mem_sup_right hy
    · rw [hr]; exact sup_subset_of_subset h₁ h₂
  refine Subring.closure_induction (p := fun x _ => P x) ?_ ?_ ?_ ?_ ?_ ?_ hx
  · intro x hx
    rcases hx with hx | hx
    · exact hbase h₁ le_sup_left x hx
    · exact hbase h₂ le_sup_right x hx
  · exact hbase h₁ le_sup_left 0 (zero_mem _)
  · exact hbase h₁ le_sup_left 1 (one_mem _)
  · rintro x y - - hx hy
    obtain ⟨E, _, _, _, ψ, hx', hy', h⟩ := hmerge hx hy
    exact ⟨E, _, _, inferInstance, ψ, add_mem hx' hy', h⟩
  · rintro x - ⟨E, _, _, _, ψ, hx', h⟩
    exact ⟨E, _, _, inferInstance, ψ, neg_mem hx', h⟩
  · rintro x y - - hx hy
    obtain ⟨E, _, _, _, ψ, hx', hy', h⟩ := hmerge hx hy
    exact ⟨E, _, _, inferInstance, ψ, mul_mem hx' hy', h⟩

/-- Finite subsets: merge pointwise images. -/
theorem IndEtImg.of_forall_mem {H : Subring Ω}
    (h : ∀ x ∈ H, ∃ (E : Type u) (_ : CommRing E) (_ : Algebra A E) (_ : Algebra.Etale A E)
      (ψ : E →ₐ[A] Ω), x ∈ ψ.range ∧ (ψ.range : Set Ω) ⊆ H) (hA : A ≤ H) : IndEtImg A H := by
  classical
  intro s hs
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨A, inferInstance, inferInstance, inferInstance, Algebra.ofId A Ω, by simp, ?_⟩
    rintro _ ⟨a, rfl⟩; exact hA a.2
  | insert a s has ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    obtain ⟨E₁, _, _, _, ψ₁, hs₁, h₁⟩ := ih hs.2
    obtain ⟨E₂, _, _, _, ψ₂, ha₂, h₂⟩ := h a hs.1
    obtain ⟨he, hr⟩ := merge_etale_images ψ₁ ψ₂
    refine ⟨E₁ ⊗[A] E₂, inferInstance, inferInstance, he,
      Algebra.TensorProduct.productMap ψ₁ ψ₂, ?_, ?_⟩
    · rw [hr, Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨Algebra.mem_sup_right ha₂, hs₁.trans fun x hx => Algebra.mem_sup_left hx⟩
    · rw [hr]; exact sup_subset_of_subset h₁ h₂

/-- **Joins of `IndEtImg` subrings are `IndEtImg`.** -/
theorem IndEtImg.sup {H₁ H₂ : Subring Ω} (h₁ : IndEtImg A H₁) (h₂ : IndEtImg A H₂) :
    IndEtImg A (H₁ ⊔ H₂) :=
  IndEtImg.of_forall_mem (fun x hx => h₁.exists_of_mem_sup h₂ hx) (h₁.le.trans le_sup_left)

/-- **Normality** over a normal domain. -/
theorem IndEtImg.isIntegrallyClosed [IsDomain A] [IsIntegrallyClosed A] {H : Subring Ω}
    (e : IndEtImg A H) : IsIntegrallyClosed H := by
  refine isIntegrallyClosed_of_locally H fun s hs => ?_
  obtain ⟨E, _, _, _, ψ, hsψ, hψH⟩ := e s hs
  exact ⟨ψ.range.toSubring, hsψ, hψH, isIntegrallyClosed_range_subring A E ψ⟩

section AlgClosed

variable [IsAlgClosed Ω]

/-- **Zariski's main theorem for `IndEtImg`**: a henselian local `H` which is a union of étale
images lies in `Ā_{p̄}`. -/
theorem IndEtImg.le_locAt {H : Subring Ω} [HenselianLocalRing H] (e : IndEtImg A H) :
    H ≤ locAt (intClosure A) (contrPrime H e.le) := by
  haveI := isLocalRing_intClosure_of_henselian H
  intro x hx
  obtain ⟨E, _, _, _, ψ, hxψ, hψH⟩ := e {x} (by simpa using hx)
  obtain ⟨z, hz⟩ := hxψ (Finset.mem_coe.2 (Finset.mem_singleton_self x))
  let ρ : E →+* H :=
    { toFun := fun w => ⟨ψ w, hψH ⟨w, rfl⟩⟩
      map_one' := Subtype.ext ψ.map_one
      map_mul' := fun a b => Subtype.ext (ψ.map_mul a b)
      map_zero' := Subtype.ext ψ.map_zero
      map_add' := fun a b => Subtype.ext (ψ.map_add a b) }
  haveI : ((maximalIdeal H).comap ρ).IsPrime := Ideal.comap_isPrime _ _
  have hZ := zariskisMainProperty_of_etale (R := A) (S := E) ((maximalIdeal H).comap ρ)
  obtain ⟨r, hrq, hrint, hr⟩ := Algebra.zariskisMainProperty_iff.1 hZ
  obtain ⟨m, hm⟩ := hr z
  have hrΩ : IsIntegral A (ψ r) := by simpa using hrint.map ψ
  have hmΩ : IsIntegral A ((ψ r) ^ m * x) := by
    have := hm.map ψ; rw [map_mul, map_pow] at this; rwa [← hz]
  have hrH : IsUnit (ρ r) := by
    by_contra hc; exact hrq ((mem_maximalIdeal _).2 hc)
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 hrH
  have hru : ψ r * (u : Ω) = 1 := congrArg Subtype.val hu
  refine ⟨⟨(ψ r) ^ m * x, hmΩ⟩, ⟨(ψ r) ^ m, hrΩ.pow m⟩, ?_, mul_comm _ _⟩
  change (Subring.inclusion (intClosure_mono e.le) ⟨(ψ r) ^ m, hrΩ.pow m⟩) ∉
    maximalIdeal (intClosure H)
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not]
  have hrC : IsUnit (⟨ψ r, isIntegral_mono e.le hrΩ⟩ : intClosure H) :=
    isUnit_iff_exists_inv.2 ⟨⟨(u : Ω), isIntegral_algebraMap (x := u)⟩, Subtype.ext hru⟩
  exact hrC.pow m

variable [IsDomain A] [IsIntegrallyClosed A] {H₁ H₂ : Subring Ω} [HenselianLocalRing H₁]
  [HenselianLocalRing H₂]

/-- HS 6.1 (henselian) for `IndEtImg`. -/
theorem henselianLocalRing_join_of_indEtImg (e₁ : IndEtImg A H₁) (e₂ : IndEtImg A H₂) :
    HenselianLocalRing ↥(H₁ ⊔ H₂) := by
  haveI := (e₁.sup e₂).isIntegrallyClosed
  exact henselianLocalRing_join A H₁ H₂ e₁.le e₂.le e₁.le_locAt e₂.le_locAt

end AlgClosed

end StableAdams.HenselianJoin
