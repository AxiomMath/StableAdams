module

public import StableAdams.RingTheory.Henselian.Join.TensorProduct.NormalBase
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import StableAdams.RingTheory.Henselian.Join.TensorProduct.NormalBaseChange
import StableAdams.RingTheory.Etale.IndEtale.FilteredColimit
import StableAdams.RingTheory.Etale.IndEtale.Flat
import StableAdams.RingTheory.Henselian.FiniteConnected
import StableAdams.RingTheory.Henselian.StrictHenselization.StrictlyHenselian
import StableAdams.RingTheory.Henselian.StrictHenselization.ResidueField
import StableAdams.RingTheory.Henselian.StrictHenselization.UniversalProperty
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hübner–Schmidt 6.4 for local factors over an arbitrary base

`hs64LocalStmt` is, verbatim, the body of `StableAdams.EtaleHomotopyType.HS64Local` (with all
names fully qualified); **`hs64LocalStmt_holds`** proves it.

Proof.  Put `A' = MvPolynomial A ℤ`, a normal domain with `A' ↠ A`.  For each factor `Dᵢ` with
residue field `kᵢ`, the strict henselization `Hᵢ = Sh A' kᵢ` (standard-étale
neighbourhood colimit) has a unique `A'`-map `hᵢ : Hᵢ → Dᵢ` over `kᵢ` (`existsUnique_lift`, with the
residue map as point: its kernel is the maximal ideal and it is surjective), and `hᵢ` is surjective
(`surjective_of_lift`).  `Hᵢ` is a henselian local domain, flat and ind-étale over `A'`, so
`H₁ ⊗[A'] H₂` is quasi-acyclic and satisfies the trichotomy (`isQuasiAcyclic_tensor_normal`,
`tri_tensor_normal`).  The induced
`H₁ ⊗[A'] H₂ → D₁ ⊗[A] D₂` is surjective; quasi-acyclicity passes along it
(`isQuasiAcyclic_of_finite`) and the trichotomy is transported along the commuting squares
(`resEquivSurj`, `sideSep_transfer`).  No domain, normality or nonvanishing hypothesis on `A`,
`D₁`, `D₂` or `D₁ ⊗[A] D₂` is used; the zero tensor product has no maximal ideals and is
quasi-acyclic vacuously.
-/

namespace StableAdams.HenselianJoin

open IsLocalRing StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.StrictHenselization
open scoped TensorProduct

universe u

/-- The statement of `StableAdams.EtaleHomotopyType.HS64Local`, verbatim with qualified names. -/
def hs64LocalStmt : Prop :=
  ∀ (A D₁ D₂ : Type u) [CommRing A] [CommRing D₁] [CommRing D₂] [Algebra A D₁] [Algebra A D₂],
    StableAdams.EtaleHomotopyType.IsIndEtale A D₁ → StableAdams.EtaleHomotopyType.IsIndEtale A D₂ →
      HenselianLocalRing D₁ → HenselianLocalRing D₂ →
      StableAdams.EtaleHomotopyType.IsQuasiAcyclic (D₁ ⊗[A] D₂) ∧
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

section Core

variable (A D₁ D₂ : Type u) [CommRing A] [CommRing D₁] [CommRing D₂] [Algebra A D₁] [Algebra A D₂]
  [HenselianLocalRing D₁] [HenselianLocalRing D₂]
  (h₁ : StableAdams.EtaleHomotopyType.IsIndEtale A D₁) (h₂ : StableAdams.EtaleHomotopyType.IsIndEtale A D₂)

/-- The normal base `MvPolynomial A ℤ ↠ A`. -/
noncomputable abbrev baseMap : MvPolynomial A ℤ →+* A :=
  (MvPolynomial.aeval (R := ℤ) (fun a : A => a)).toRingHom

theorem baseMap_surjective : Function.Surjective (baseMap A) := fun a =>
  ⟨MvPolynomial.X a, by simp [baseMap]⟩

include h₁ h₂ in
/-- **HS 6.4 for henselian local ind-étale factors over an arbitrary base.** -/
theorem hs64_local_core :
    StableAdams.EtaleHomotopyType.IsQuasiAcyclic (D₁ ⊗[A] D₂) ∧
      ∀ (m : Ideal (D₁ ⊗[A] D₂)) [m.IsMaximal], Tri A D₁ D₂ m := by
  classical
  let A' := MvPolynomial A ℤ
  letI : Algebra A' A := (baseMap A).toAlgebra
  have hσ : Function.Surjective (algebraMap A' A) := baseMap_surjective A
  letI : Algebra A' D₁ := ((algebraMap A D₁).comp (algebraMap A' A)).toAlgebra
  letI : Algebra A' D₂ := ((algebraMap A D₂).comp (algebraMap A' A)).toAlgebra
  haveI : IsScalarTower A' A D₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower A' A D₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- the factors over the normal base
  have hlift : ∀ (D : Type u) [CommRing D] [HenselianLocalRing D] [Algebra A D] [Algebra A' D]
      [IsScalarTower A' A D], StableAdams.EtaleHomotopyType.IsIndEtale A D →
      ∃ h : Sh A' (ResidueField D) →ₐ[A'] D, Function.Surjective h ∧
        ∀ x, residue D (h x) = Φ x := by
    intro D _ _ _ _ _ hD
    let β : D →ₐ[A'] ResidueField D := IsScalarTower.toAlgHom A' D (ResidueField D)
    have hβ : ∀ b, β b = 0 ↔ b ∈ maximalIdeal D := fun b => residue_eq_zero_iff b
    obtain ⟨h, hh, -⟩ := existsUnique_lift hβ fun x => by
      obtain ⟨b, hb⟩ := residue_surjective (R := D) (Φ x)
      exact ⟨b, hb⟩
    have hh' : ∀ x, residue D (h x) = Φ x := hh
    exact ⟨h, surjective_of_lift hσ h hh' hD, hh'⟩
  obtain ⟨g₁, hg₁, -⟩ := hlift D₁ h₁
  obtain ⟨g₂, hg₂, -⟩ := hlift D₂ h₂
  set H₁ := Sh A' (ResidueField D₁)
  set H₂ := Sh A' (ResidueField D₂)
  haveI : IsDomain H₁ := isDomain_sh A' _
  haveI : IsDomain H₂ := isDomain_sh A' _
  have e₁ : IsIndEtale A' H₁ := isIndEtale_of_colimit (isIndEtale_sh A' _)
  have e₂ : IsIndEtale A' H₂ := isIndEtale_of_colimit (isIndEtale_sh A' _)
  -- the comparison map
  set T' := H₁ ⊗[A'] H₂
  set T := D₁ ⊗[A] D₂
  let f₁ : H₁ →ₐ[A'] T := (Algebra.TensorProduct.includeLeft (R := A) (S := A')).comp g₁
  let f₂ : H₂ →ₐ[A'] T :=
    ((Algebra.TensorProduct.includeRight (R := A) (A := D₁) (B := D₂)).restrictScalars A').comp g₂
  let π : T' →ₐ[A'] T := Algebra.TensorProduct.productMap f₁ f₂
  have hπt : ∀ x y, π (x ⊗ₜ y) = g₁ x ⊗ₜ g₂ y := fun x y => by
    change f₁ x * f₂ y = _
    simp only [f₁, f₂, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hπ : Function.Surjective π := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero π⟩
    | tmul a b =>
      obtain ⟨x, rfl⟩ := hg₁ a
      obtain ⟨y, rfl⟩ := hg₂ b
      exact ⟨x ⊗ₜ y, hπt x y⟩
    | add s t hs ht =>
      obtain ⟨x, rfl⟩ := hs
      obtain ⟨y, rfl⟩ := ht
      exact ⟨x + y, map_add π x y⟩
  have hsqL : (π : T' →+* T).comp (Algebra.TensorProduct.includeLeftRingHom (R := A')) =
      (Algebra.TensorProduct.includeLeftRingHom (R := A)).comp (g₁ : H₁ →+* D₁) := by
    ext x
    change π (x ⊗ₜ 1) = g₁ x ⊗ₜ 1
    rw [hπt, map_one]
  have hsqR : (π : T' →+* T).comp
      (Algebra.TensorProduct.includeRight (R := A') (A := H₁) (B := H₂)).toRingHom =
      (Algebra.TensorProduct.includeRight (R := A) (A := D₁) (B := D₂)).toRingHom.comp
        (g₂ : H₂ →+* D₂) := by
    ext y
    change π (1 ⊗ₜ y) = 1 ⊗ₜ g₂ y
    rw [hπt, map_one]
  have hQA' : StableAdams.EtaleHomotopyType.IsQuasiAcyclic T' := isQuasiAcyclic_tensor_normal e₁ e₂
  refine ⟨?_, fun m _ => ?_⟩
  · letI : Algebra T' T := (π : T' →+* T).toAlgebra
    haveI : Module.Finite T' T := Module.Finite.of_surjective (Algebra.linearMap T' T) hπ
    exact StableAdams.EtaleHomotopyType.isQuasiAcyclic_of_finite hQA'
  · haveI hm' : (m.comap (π : T' →+* T)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ hπ
    rcases tri_tensor_normal e₁ e₂ (m.comap (π : T' →+* T)) with hsc | hl | hr
    · haveI := hsc
      exact Or.inl (StrictHenselization.isSepClosed_of_ringEquiv
        (resEquivSurj (π : T' →+* T) hπ (m.comap (π : T' →+* T)) m rfl))
    · exact Or.inr (Or.inl ((sideSep_transfer _ _ (g₁ : H₁ →+* D₁) (π : T' →+* T) hg₁ hπ hsqL
        m).1 hl))
    · exact Or.inr (Or.inr ((sideSep_transfer _ _ (g₂ : H₂ →+* D₂) (π : T' →+* T) hg₂ hπ hsqR
        m).1 hr))

end Core

/-- The statement of `StableAdams.EtaleHomotopyType.HS64Local` holds. -/
theorem hs64LocalStmt_holds : hs64LocalStmt.{u} :=
  fun A D₁ D₂ _ _ _ _ _ h₁ h₂ _ _ => hs64_local_core A D₁ D₂ h₁ h₂

end StableAdams.HenselianJoin
