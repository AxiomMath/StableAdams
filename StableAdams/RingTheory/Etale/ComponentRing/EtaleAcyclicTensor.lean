module

public import StableAdams.RingTheory.Etale.ComponentRing.QuasiAcyclic
public import StableAdams.RingTheory.Etale.ComponentRing.EtaleAcyclic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import StableAdams.RingTheory.Henselian.StrictHenselization.ResidueField
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hübner–Schmidt Thm. 7.10 (ring form) from Thm. 6.4

* `Component.residueEquiv`: the residue field of the component ring `CompRing x` is `κ(m)` for
  the closed point `m` of the component.
* `Component.closedPt_eq`: a maximal ideal is the closed point of its own component.
* **`isEtaleAcyclic_tensor_of_HS64`**: given `HS64`, the tensor product of two ind-étale, étale
  acyclic `A`-algebras is étale acyclic. Both directions of Prop. 7.9
  (`isEtaleAcyclic_iff_isStrictlyHenselian`) are used: the factors are quasi-acyclic, and the
  components of the tensor product are henselian by `HS64`. Their residue fields `κ(m)` are
  separably closed in case (1). In case (2), `κ(m)` is algebraic over the separably closed
  `κ(mᵢ)`. This is the proof of Hübner–Schmidt 7.10.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct IsLocalRing

namespace StableAdams.EtaleHomotopyType

namespace Component

variable {R : Type u} [CommRing R] (x : PrimeSpectrum R) [IsLocalRing (CompRing x)]

/-- The residue field of the component ring is `κ(m)` for the closed point `m`. -/
def residueEquiv (m : Ideal R) [m.IsMaximal] (hm : (closedPt x).asIdeal = m) :
    ResidueField (CompRing x) ≃+* m.ResidueField :=
  have h₁ : Function.Surjective ((residue (CompRing x)).comp (algebraMap R (CompRing x))) :=
    residue_surjective.comp (algebraMap_surjective x)
  have h₂ : Function.Surjective (algebraMap R m.ResidueField) := by
    rw [IsScalarTower.algebraMap_eq R (R ⧸ m) m.ResidueField]
    exact (Ideal.bijective_algebraMap_quotient_residueField m).2.comp Ideal.Quotient.mk_surjective
  have hk : RingHom.ker ((residue (CompRing x)).comp (algebraMap R (CompRing x))) =
      RingHom.ker (algebraMap R m.ResidueField) := by
    rw [ker_residue_comp, Ideal.ker_algebraMap_residueField, hm]
  (RingHom.quotientKerEquivOfSurjective h₁).symm.trans
    ((Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective h₂))

/-- A maximal ideal is the closed point of its own component. -/
lemma closedPt_eq (hx : x.asIdeal.IsMaximal) : (closedPt x).asIdeal = x.asIdeal := by
  obtain ⟨y, hy⟩ : x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (CompRing x))) := by
    rw [range_comap]; exact mem_connectedComponent
  have hle : x.asIdeal ≤ (closedPt x).asIdeal := by
    have h1 : x.asIdeal = y.asIdeal.comap (algebraMap R (CompRing x)) :=
      (congrArg PrimeSpectrum.asIdeal hy).symm
    rw [h1, closedPt_asIdeal]
    exact Ideal.comap_mono (le_maximalIdeal y.isPrime.ne_top)
  exact (hx.eq_of_le (isMaximal_closedPt x).ne_top hle).symm

end Component

open Component

/-- **Hübner–Schmidt, Thm. 7.10 (ring form, two factors), from Thm. 6.4.** -/
theorem isEtaleAcyclic_tensor_of_HS64 (hHS : HS64.{u}) {A B₁ B₂ : Type u} [CommRing A]
    [CommRing B₁] [CommRing B₂] [Algebra A B₁] [Algebra A B₂] (h₁ : IsIndEtale A B₁)
    (h₂ : IsIndEtale A B₂) (a₁ : IsEtaleAcyclic (AlgebraicGeometry.Spec (.of B₁)))
    (a₂ : IsEtaleAcyclic (AlgebraicGeometry.Spec (.of B₂))) :
    IsEtaleAcyclic (AlgebraicGeometry.Spec (.of (B₁ ⊗[A] B₂))) := by
  have sh₁ := (isEtaleAcyclic_iff_isStrictlyHenselian B₁).mp a₁
  have sh₂ := (isEtaleAcyclic_iff_isStrictlyHenselian B₂).mp a₂
  obtain ⟨hq, hdich⟩ := hHS A B₁ B₂ h₁ h₂ (fun x => (sh₁ x).toHenselianLocalRing)
    (fun x => (sh₂ x).toHenselianLocalRing)
  -- separable closedness of `κ(mᵢ)` for maximal `mᵢ` of an acyclic factor
  have hfac : ∀ {C : Type u} [CommRing C], (∀ x : PrimeSpectrum C, IsStrictlyHenselian
      (CompRing x)) → ∀ (n : Ideal C) [n.IsMaximal], IsSepClosed n.ResidueField := by
    intro C _ sh n hn
    let xn : PrimeSpectrum C := ⟨n, hn.isPrime⟩
    have := sh xn
    have : IsSepClosed (ResidueField (CompRing xn)) := IsStrictlyHenselian.isSepClosed
    exact StrictHenselization.isSepClosed_of_ringEquiv (residueEquiv xn n (closedPt_eq xn hn))
  refine (isEtaleAcyclic_iff_isStrictlyHenselian _).mpr fun y => ?_
  have := hq y
  let m := (closedPt y).asIdeal
  have : m.IsMaximal := isMaximal_closedPt y
  suffices IsSepClosed m.ResidueField from
    { isSepClosed := StrictHenselization.isSepClosed_of_ringEquiv (residueEquiv y m rfl).symm }
  rcases hdich m with h | ⟨hmax, hsep⟩ | ⟨hmax, hsep⟩
  · exact h
  · have := @hfac B₁ _ sh₁ (m.comap (Algebra.TensorProduct.includeLeftRingHom (R := A))) hmax
    let := (Ideal.ResidueField.map _ m (Algebra.TensorProduct.includeLeftRingHom (R := A))
      rfl).toAlgebra
    exact Algebra.IsAlgebraic.isSepClosed
      (F := (m.comap (Algebra.TensorProduct.includeLeftRingHom (R := A))).ResidueField)
  · have := @hfac B₂ _ sh₂
      (m.comap (Algebra.TensorProduct.includeRight (R := A) (A := B₁)).toRingHom) hmax
    let := (Ideal.ResidueField.map _ m
      (Algebra.TensorProduct.includeRight (R := A) (A := B₁)).toRingHom rfl).toAlgebra
    exact Algebra.IsAlgebraic.isSepClosed
      (F := (m.comap (Algebra.TensorProduct.includeRight (R := A) (A := B₁)).toRingHom).ResidueField)

end StableAdams.EtaleHomotopyType
