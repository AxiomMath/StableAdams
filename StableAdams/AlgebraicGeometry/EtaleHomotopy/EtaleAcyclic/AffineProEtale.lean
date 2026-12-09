module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.EtaleAcyclic.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The remaining joins input, stated as a hypothesis

**Affine pro-étale `X`-schemes** (Hübner–Schmidt, before Prop. 7.14): `t : T ⟶ X` is an inverse
limit of affine étale `X`-schemes. Concretely `T ≅ Spec (colim F)` for a small filtered diagram of
rings `F`, with étale structure maps `Spec (F j) ⟶ X` compatible with the transition maps
(`IsAffineProEtale`).

`HS714` is the étale case (i) of Hübner–Schmidt, *The tame site of a scheme*, Prop. 7.14
(arXiv 2004.05468, author PDF p. 16), with its exact hypotheses:
`X` such that every finite subset lies in an affine open, and `T₀, …, Tₙ` affine pro-étale
`X`-schemes that are étale acyclic (and affine). Its conclusion is weakened here to "the fibre
product over `X` is étale acyclic", which is all that is used.

Hübner–Schmidt derive 7.14 from their Thm. 7.10, which rests on Artin's joins theorem (their
Thm. 6.1 = Artin 1971, Thms. 2.2/2.5, and Prop. 7.9 = Artin 3.2, cited without proof). **This file
assumes nothing**: `HS714` is a `Prop`, used only as an explicit hypothesis, never as an axiom or
instance.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

/-- `t : T ⟶ X` is an **affine pro-étale** `X`-scheme: an inverse limit of affine étale `X`-schemes,
presented by a small filtered diagram of rings. -/
def IsAffineProEtale {T X : Scheme.{u}} (t : T ⟶ X) : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ CommRingCat.{u})
    (τ : ∀ j, Spec (F.obj j) ⟶ X) (e : T ≅ Spec (colimit F)),
    (∀ j, Etale (τ j)) ∧ (∀ {i j} (f : i ⟶ j), Spec.map (F.map f) ≫ τ i = τ j) ∧
      ∀ j, e.hom ≫ Spec.map (colimit.ι F j) ≫ τ j = t

/-- **Hübner–Schmidt, Prop. 7.14 (i), étale case** (acyclicity part), as a statement. -/
def HS714 : Prop :=
  ∀ (X : Scheme.{u}), (∀ s : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ s, x ∈ U) →
    ∀ (n : ℕ) (T : Fin (n + 1) → Scheme.{u}) (t : ∀ i, T i ⟶ X),
      (∀ i, IsAffine (T i)) → (∀ i, IsAffineProEtale (t i)) → (∀ i, IsEtaleAcyclic (T i)) →
        IsEtaleAcyclic (widePullback X T t)

end StableAdams.EtaleHomotopyType
