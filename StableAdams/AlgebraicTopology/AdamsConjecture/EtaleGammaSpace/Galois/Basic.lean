module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Aesop.Main
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Galois symmetries of simplicial schemes defined over the integers

Since `Spec ℤ` is terminal, `X_ℤ ×_{Spec ℤ} Spec K` is the product `X_ℤ ⨯ Spec K`
(`specZIsTerminal`); we use that product.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.AlgebraicPermutativeCategories

variable (K : Type u) [Field K]

/-- `Gal(K)`: the group of all (not necessarily continuous) field automorphisms of `K`. -/
abbrev Gal := K ≃+* K

variable {K}

/-- The automorphism of `Spec K` induced by a field automorphism. -/
noncomputable def galSpec (ρ : Gal K) : Spec (.of K) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom ρ.toRingHom)

@[simp] lemma galSpec_one : galSpec (1 : Gal K) = 𝟙 _ := by
  simp [galSpec]; rfl

lemma galSpec_mul (ρ σ : Gal K) : galSpec (ρ * σ) = galSpec ρ ≫ galSpec σ := by
  simp only [galSpec, ← Spec.map_comp]
  rfl

variable (K) in
/-- Base change from `ℤ` to `K` of a scheme, as the product with `Spec K`. -/
noncomputable abbrev baseChangeFunctor : Scheme.{u} ⥤ Scheme.{u} where
  obj Y := Y ⨯ Spec (.of K)
  map f := prod.map f (𝟙 _)

/-- The Galois action on the base change: `1 ⨯ Spec ρ`. -/
noncomputable def galBC (ρ : Gal K) : baseChangeFunctor K ⟶ baseChangeFunctor K where
  app Y := prod.map (𝟙 Y) (galSpec ρ)

@[simp] lemma galBC_app (ρ : Gal K) (Y : Scheme.{u}) :
    (galBC ρ).app Y = prod.map (𝟙 Y) (galSpec ρ) := rfl

variable (K) in
/-- The base change of a simplicial scheme over `ℤ`. -/
noncomputable def baseChange (XZ : SimplicialObject Scheme.{u}) : SimplicialObject Scheme.{u} :=
  XZ ⋙ baseChangeFunctor K

/-- The action of `ρ ∈ Gal(K)` on `X = X_ℤ × Spec K` through the
second factor. -/
noncomputable def galAct (XZ : SimplicialObject Scheme.{u}) (ρ : Gal K) :
    baseChange K XZ ⟶ baseChange K XZ :=
  Functor.whiskerLeft XZ (galBC ρ)

end StableAdams.AlgebraicPermutativeCategories
