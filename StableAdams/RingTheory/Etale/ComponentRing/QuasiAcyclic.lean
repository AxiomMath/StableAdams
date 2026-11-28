module

public import StableAdams.RingTheory.Etale.ComponentRing.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RingHom.Etale

@[expose] public section

/-!
# The algebraic joins input (Hübner–Schmidt, Thm. 6.4), stated as a hypothesis

* `IsQuasiAcyclic B` (Artin; Hübner–Schmidt §6): every component ring `CompRing x` of `B`
  (`Component.CompRing`, the localization at the idempotents `e ∉ x`) is a henselian local ring.
* `IsIndEtale A B`: `B` is a filtered colimit of étale `A`-algebras, presented by a small filtered
  diagram of rings with compatible étale structure maps. This is the ring form of
  `IsAffineProEtale`.
* `HS64`: **Hübner–Schmidt, Thm. 6.4 (Artin)**, for two factors. Let `B₁, B₂` be ind-étale,
  quasi-acyclic `A`-algebras. Then `B = B₁ ⊗[A] B₂` is quasi-acyclic, and every maximal ideal
  `m ⊂ B` satisfies one of:
  (1) `κ(m)` is separably closed;
  (2) for some `i`, `mᵢ = m ∩ Bᵢ` is maximal and `κ(m)` is a separable (algebraic) extension of
      `κ(mᵢ)`.
  No hypothesis excludes `B = 0`; then both conclusions are vacuous.

`HS64` is a `Prop` used only as an explicit hypothesis, never as an axiom or instance. The
algebraic proof (joins, prime sums, no polygons, Hübner–Schmidt 6.1/6.3) is not part of this
development.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace StableAdams.EtaleHomotopyType

/-- **Quasi-acyclic rings**: every component ring is a henselian local ring. -/
def IsQuasiAcyclic (B : Type u) [CommRing B] : Prop :=
  ∀ x : PrimeSpectrum B, HenselianLocalRing (Component.CompRing x)

/-- **Ind-étale algebras**: filtered colimits of étale algebras, presented by a small filtered
diagram of rings with compatible étale structure maps. -/
def IsIndEtale (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ CommRingCat.{u})
    (α : ∀ j, CommRingCat.of A ⟶ F.obj j) (e : colimit F ≅ CommRingCat.of B),
    (∀ j, (α j).hom.Etale) ∧ (∀ {i j} (f : i ⟶ j), α i ≫ F.map f = α j) ∧
      ∀ j, α j ≫ colimit.ι F j ≫ e.hom = CommRingCat.ofHom (algebraMap A B)

/-- **Hübner–Schmidt, Thm. 6.4 (Artin)**, binary case, as a statement. -/
def HS64 : Prop :=
  ∀ (A B₁ B₂ : Type u) [CommRing A] [CommRing B₁] [CommRing B₂] [Algebra A B₁] [Algebra A B₂],
    IsIndEtale A B₁ → IsIndEtale A B₂ → IsQuasiAcyclic B₁ → IsQuasiAcyclic B₂ →
      IsQuasiAcyclic (B₁ ⊗[A] B₂) ∧
      ∀ (m : Ideal (B₁ ⊗[A] B₂)) [m.IsMaximal],
        IsSepClosed m.ResidueField ∨
        ((m.comap (Algebra.TensorProduct.includeLeftRingHom (R := A))).IsMaximal ∧
          letI := (Ideal.ResidueField.map _ m (Algebra.TensorProduct.includeLeftRingHom (R := A))
            rfl).toAlgebra
          Algebra.IsSeparable
            (m.comap (Algebra.TensorProduct.includeLeftRingHom (R := A))).ResidueField
            m.ResidueField) ∨
        ((m.comap (Algebra.TensorProduct.includeRight (R := A) (A := B₁)).toRingHom).IsMaximal ∧
          letI := (Ideal.ResidueField.map _ m
            (Algebra.TensorProduct.includeRight (R := A) (A := B₁)).toRingHom rfl).toAlgebra
          Algebra.IsSeparable
            (m.comap (Algebra.TensorProduct.includeRight (R := A) (A := B₁)).toRingHom).ResidueField
            m.ResidueField)

end StableAdams.EtaleHomotopyType
