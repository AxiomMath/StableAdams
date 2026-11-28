module

public import StableAdams.RingTheory.Etale.ComponentRing.QuasiAcyclic
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.ArtinSplitting
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.Etale.ComponentRing.EtaleAcyclicPullback
import StableAdams.RingTheory.Etale.ComponentRing.IndEtale
import StableAdams.RingTheory.Etale.ComponentRing.TensorProduct
import StableAdams.RingTheory.Henselian.StrictHenselization.ResidueField
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reducing Hübner–Schmidt 6.4 to henselian local factors

`HS64Local` is the statement of `HS64` restricted to ind-étale `A`-algebras `D₁, D₂` that are
henselian local rings. This is the setting of Hübner–Schmidt 6.3, where every ind-étale henselian
local factor is integral over a henselization `Aʰ_p`. **`hs64_of_local : HS64Local → HS64`**
is proved by the component plumbing of this development:
* the component rings of the factors are ind-étale (`isIndEtale_compRing`) and henselian local;
* the component rings of `B₁ ⊗ B₂` are those of `D₁ ⊗ D₂` (`compRing_tensor`,
  `isQuasiAcyclic_tensor_of_components`);
* maximal ideals, their contractions and their residue fields correspond along the surjective
  localizations at idempotents (`resEquiv`).

Consequently `artinCechSplitting_of_finiteAffine_of_HS64Local`.
-/

noncomputable section

universe u

open TensorProduct

namespace StableAdams.EtaleHomotopyType

/-- **Hübner–Schmidt 6.4 for henselian local ind-étale factors**, as a statement. -/
def HS64Local : Prop :=
  ∀ (A D₁ D₂ : Type u) [CommRing A] [CommRing D₁] [CommRing D₂] [Algebra A D₁] [Algebra A D₂],
    IsIndEtale A D₁ → IsIndEtale A D₂ → HenselianLocalRing D₁ → HenselianLocalRing D₂ →
      IsQuasiAcyclic (D₁ ⊗[A] D₂) ∧
      ∀ (m : Ideal (D₁ ⊗[A] D₂)) [m.IsMaximal],
        IsSepClosed m.ResidueField ∨
        ((m.comap (Algebra.TensorProduct.includeLeftRingHom (R := A))).IsMaximal ∧
          letI := (Ideal.ResidueField.map _ m (Algebra.TensorProduct.includeLeftRingHom (R := A))
            rfl).toAlgebra
          Algebra.IsSeparable
            (m.comap (Algebra.TensorProduct.includeLeftRingHom (R := A))).ResidueField
            m.ResidueField) ∨
        ((m.comap (Algebra.TensorProduct.includeRight (R := A) (A := D₁)).toRingHom).IsMaximal ∧
          letI := (Ideal.ResidueField.map _ m
            (Algebra.TensorProduct.includeRight (R := A) (A := D₁)).toRingHom rfl).toAlgebra
          Algebra.IsSeparable
            (m.comap (Algebra.TensorProduct.includeRight (R := A) (A := D₁)).toRingHom).ResidueField
            m.ResidueField)

/-- Residue fields at maximal ideals are unchanged along surjections. -/
def resEquiv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Surjective f)
    (I' : Ideal R) [I'.IsPrime] (I : Ideal S) [I.IsMaximal] (h : I' = I.comap f) :
    I'.ResidueField ≃+* I.ResidueField :=
  RingEquiv.ofBijective (Ideal.ResidueField.map I' I f h) ⟨(Ideal.ResidueField.map I' I f h).injective,
    fun z => by
      have hs : Function.Surjective (algebraMap S I.ResidueField) := by
        rw [IsScalarTower.algebraMap_eq S (S ⧸ I) I.ResidueField]
        exact (Ideal.bijective_algebraMap_quotient_residueField I).2.comp
          Ideal.Quotient.mk_surjective
      obtain ⟨s, rfl⟩ := hs z
      obtain ⟨r, rfl⟩ := hf s
      exact ⟨algebraMap R I'.ResidueField r, Ideal.ResidueField.map_algebraMap _ _ _ _ r⟩⟩

lemma resEquiv_algebraMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (I' : Ideal R) [I'.IsPrime] (I : Ideal S) [I.IsMaximal]
    (h : I' = I.comap f) (r : R) :
    resEquiv f hf I' I h (algebraMap R I'.ResidueField r) = algebraMap S I.ResidueField (f r) :=
  Ideal.ResidueField.map_algebraMap _ _ _ _ r

lemma isMaximal_of_comap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) {I : Ideal S} [I.IsPrime] (h : (I.comap f).IsMaximal) :
    I.IsMaximal := by
  have := Ideal.map_comap_of_surjective f hf I
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective f hf h with h1 | h1
  · exact absurd (this ▸ h1) (Ideal.IsPrime.ne_top ‹_›)
  · rwa [this] at h1

open Component

/-- **`HS64Local → HS64`.** -/
theorem hs64_of_local (hL : HS64Local.{u}) : HS64.{u} := by
  intro A B₁ B₂ _ _ _ _ _ h₁ h₂ q₁ q₂
  have hloc : ∀ (y₁ : PrimeSpectrum B₁) (y₂ : PrimeSpectrum B₂), _ := fun y₁ y₂ =>
    hL A (CompRing y₁) (CompRing y₂) (isIndEtale_compRing h₁ y₁) (isIndEtale_compRing h₂ y₂)
      (q₁ y₁) (q₂ y₂)
  refine ⟨isQuasiAcyclic_tensor_of_components fun y₁ y₂ => (hloc y₁ y₂).1, fun m hm => ?_⟩
  let y : PrimeSpectrum (B₁ ⊗[A] B₂) := ⟨m, hm.isPrime⟩
  let y₁ := leftPt A y
  let y₂ := rightPt A y
  let Ψ := (tensorMap A y₁ y₂).toRingHom
  have hΨ : Function.Surjective Ψ := Algebra.TensorProduct.map_surjective _ _
    (algebraMap_surjective y₁) (algebraMap_surjective y₂)
  obtain ⟨y', hy', -⟩ := compRing_tensor (A := A) y
  have hmm : m = y'.asIdeal.comap Ψ := (congrArg PrimeSpectrum.asIdeal hy').symm
  have : y'.asIdeal.IsMaximal := isMaximal_of_comap Ψ hΨ (hmm ▸ hm)
  let e₂ := resEquiv Ψ hΨ m y'.asIdeal hmm
  rcases (hloc y₁ y₂).2 y'.asIdeal with hsc | ⟨hmax, hsep⟩ | ⟨hmax, hsep⟩
  · exact Or.inl (StrictHenselization.isSepClosed_of_ringEquiv e₂.symm)
  · right; left
    let n₁ := y'.asIdeal.comap (Algebra.TensorProduct.includeLeftRingHom (R := A))
    let m₁ := m.comap (Algebra.TensorProduct.includeLeftRingHom (R := A) (B := B₂))
    have hsq : ∀ b : B₁, Ψ (Algebra.TensorProduct.includeLeftRingHom (R := A) (B := B₂) b) =
        Algebra.TensorProduct.includeLeftRingHom (algebraMap B₁ (CompRing y₁) b) := fun b => by
      change tensorMap A y₁ y₂ (b ⊗ₜ 1) = algebraMap B₁ (CompRing y₁) b ⊗ₜ 1
      simp [tensorMap]
    have hmn : m₁ = n₁.comap (algebraMap B₁ (CompRing y₁)) := by
      ext b
      change b ⊗ₜ (1 : B₂) ∈ m ↔ algebraMap B₁ (CompRing y₁) b ⊗ₜ (1 : CompRing y₂) ∈ y'.asIdeal
      rw [hmm]
      exact Iff.of_eq (congrArg (· ∈ y'.asIdeal) (hsq b))
    have : n₁.IsMaximal := hmax
    have hm₁ : m₁.IsMaximal := by
      rw [hmn]; exact Ideal.comap_isMaximal_of_surjective _ (algebraMap_surjective y₁)
    refine ⟨hm₁, ?_⟩
    let e₁ := resEquiv (algebraMap B₁ (CompRing y₁)) (algebraMap_surjective y₁) m₁ n₁ hmn
    letI := (Ideal.ResidueField.map n₁ y'.asIdeal
      (Algebra.TensorProduct.includeLeftRingHom (R := A)) rfl).toAlgebra
    letI := (Ideal.ResidueField.map m₁ m
      (Algebra.TensorProduct.includeLeftRingHom (R := A)) rfl).toAlgebra
    have hcomm : (algebraMap m₁.ResidueField m.ResidueField).comp e₁.symm.toRingHom =
        e₂.symm.toRingHom.comp (algebraMap n₁.ResidueField y'.asIdeal.ResidueField) := by
      have H : e₂.toRingHom.comp (algebraMap m₁.ResidueField m.ResidueField) =
          (algebraMap n₁.ResidueField y'.asIdeal.ResidueField).comp e₁.toRingHom := by
        refine Ideal.ResidueField.ringHom_ext ?_
        ext b
        change e₂ (Ideal.ResidueField.map m₁ m _ rfl (algebraMap B₁ _ b)) =
          Ideal.ResidueField.map n₁ y'.asIdeal _ rfl (e₁ (algebraMap B₁ _ b))
        rw [Ideal.ResidueField.map_algebraMap, resEquiv_algebraMap, resEquiv_algebraMap,
          Ideal.ResidueField.map_algebraMap, hsq]
      refine RingHom.ext fun x => ?_
      apply e₂.injective
      have := RingHom.congr_fun H (e₁.symm x)
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.apply_symm_apply] at this ⊢
      exact this
    exact Algebra.IsSeparable.of_equiv_equiv e₁.symm e₂.symm hcomm
  · right; right
    let n₂ := y'.asIdeal.comap (Algebra.TensorProduct.includeRight (R := A)
      (A := CompRing y₁)).toRingHom
    let m₂ := m.comap (Algebra.TensorProduct.includeRight (R := A) (A := B₁)).toRingHom
    have hsq : ∀ b : B₂, Ψ ((Algebra.TensorProduct.includeRight (R := A) (A := B₁)).toRingHom b) =
        (Algebra.TensorProduct.includeRight (R := A) (A := CompRing y₁)).toRingHom
          (algebraMap B₂ (CompRing y₂) b) := fun b => by
      change tensorMap A y₁ y₂ (1 ⊗ₜ b) = 1 ⊗ₜ algebraMap B₂ (CompRing y₂) b
      simp [tensorMap]
    have hmn : m₂ = n₂.comap (algebraMap B₂ (CompRing y₂)) := by
      ext b
      change (1 : B₁) ⊗ₜ b ∈ m ↔ (1 : CompRing y₁) ⊗ₜ algebraMap B₂ (CompRing y₂) b ∈ y'.asIdeal
      rw [hmm]
      exact Iff.of_eq (congrArg (· ∈ y'.asIdeal) (hsq b))
    have : n₂.IsMaximal := hmax
    have hm₂ : m₂.IsMaximal := by
      rw [hmn]; exact Ideal.comap_isMaximal_of_surjective _ (algebraMap_surjective y₂)
    refine ⟨hm₂, ?_⟩
    let e₁ := resEquiv (algebraMap B₂ (CompRing y₂)) (algebraMap_surjective y₂) m₂ n₂ hmn
    letI := (Ideal.ResidueField.map n₂ y'.asIdeal
      (Algebra.TensorProduct.includeRight (R := A) (A := CompRing y₁)).toRingHom rfl).toAlgebra
    letI := (Ideal.ResidueField.map m₂ m
      (Algebra.TensorProduct.includeRight (R := A) (A := B₁)).toRingHom rfl).toAlgebra
    have hcomm : (algebraMap m₂.ResidueField m.ResidueField).comp e₁.symm.toRingHom =
        e₂.symm.toRingHom.comp (algebraMap n₂.ResidueField y'.asIdeal.ResidueField) := by
      have H : e₂.toRingHom.comp (algebraMap m₂.ResidueField m.ResidueField) =
          (algebraMap n₂.ResidueField y'.asIdeal.ResidueField).comp e₁.toRingHom := by
        refine Ideal.ResidueField.ringHom_ext ?_
        ext b
        change e₂ (Ideal.ResidueField.map m₂ m _ rfl (algebraMap B₂ _ b)) =
          Ideal.ResidueField.map n₂ y'.asIdeal _ rfl (e₁ (algebraMap B₂ _ b))
        rw [Ideal.ResidueField.map_algebraMap, resEquiv_algebraMap, resEquiv_algebraMap,
          Ideal.ResidueField.map_algebraMap, hsq]
      refine RingHom.ext fun x => ?_
      apply e₂.injective
      have := RingHom.congr_fun H (e₁.symm x)
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.apply_symm_apply] at this ⊢
      exact this
    exact Algebra.IsSeparable.of_equiv_equiv e₁.symm e₂.symm hcomm

/-- **The displayed Artin Čech splitting, conditional only on `HS64Local`.** -/
theorem artinCechSplitting_of_finiteAffine_of_HS64Local (hL : HS64Local.{u})
    {X : AlgebraicGeometry.Scheme.{u}}
    [CompactSpace X] (hX : ∀ s : Finset X, ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧
      ∀ x ∈ s, x ∈ U) :
    ArtinCechSplitting X :=
  artinCechSplitting_of_finiteAffine_of_HS64 (hs64_of_local hL) hX

end StableAdams.EtaleHomotopyType
