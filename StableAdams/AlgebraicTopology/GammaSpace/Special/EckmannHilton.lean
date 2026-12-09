module

public import StableAdams.AlgebraicTopology.GammaSpace.Special
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Shift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Eckmann–Hilton for the component monoid of a special Γ-space

Generic ingredients of the statement that for every `P` the coherent monoid `ΩP` is grouplike:

* `pMul_eq_of_hom`: if `π₀ A(𝟏)` carries a unital operation `m₁` whose unit is the basepoint
  component, and `π₀ A(𝟐)` carries an operation `m₂` for which the three maps
  `π₀ A(p₀), π₀ A(p₁), π₀ A(fold) : π₀ A(𝟐) → π₀ A(𝟏)` are multiplicative, then the Γ-multiplication
  of `π₀ A(𝟏)` *is* `m₁` (Eckmann–Hilton; no
  associativity is needed);
* `isGrouplike_of_hom`: if moreover `m₁` has right inverses, `A` is grouplike.
-/

open CategoryTheory Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma

section EH

variable (A : SpecialGamma.{u})

/-- **Eckmann–Hilton for special Γ-spaces.** If `m₁` is a unital operation on `π₀ A(𝟏)` with
unit the basepoint component, and `m₂` an operation on `π₀ A(𝟐)` such that the Segal projections
and the fold are multiplicative, then the Γ-multiplication of `π₀ A(𝟏)` is `m₁`. -/
theorem pMul_eq_of_hom (m₁ : (lev A 1).π₀ → (lev A 1).π₀ → (lev A 1).π₀)
    (m₂ : (lev A 2).π₀ → (lev A 2).π₀ → (lev A 2).π₀)
    (h1l : ∀ a, m₁ 1 a = a) (h1r : ∀ a, m₁ a 1 = a)
    (hp : ∀ (i : Fin 2) (u v : (lev A 2).π₀),
      SSet.mapπ₀ (projMap A i) (m₂ u v) =
        m₁ (SSet.mapπ₀ (projMap A i) u) (SSet.mapπ₀ (projMap A i) v))
    (hf : ∀ u v : (lev A 2).π₀,
      SSet.mapπ₀ (mulMap A) (m₂ u v) = m₁ (SSet.mapπ₀ (mulMap A) u) (SSet.mapπ₀ (mulMap A) v))
    (a b : (lev A 1).π₀) : a * b = m₁ a b := by
  -- the Segal bijection is multiplicative, hence so is its inverse
  have hs : ∀ u v, segπ₀ A (m₂ u v) =
      (m₁ (segπ₀ A u).1 (segπ₀ A v).1, m₁ (segπ₀ A u).2 (segπ₀ A v).2) := fun u v => by
    rw [segπ₀_apply, segπ₀_apply, segπ₀_apply, hp 0, hp 1]
  set u := (segπ₀ A).symm (a, 1)
  set v := (segπ₀ A).symm (1, b)
  have hu : segπ₀ A u = (a, 1) := Equiv.apply_symm_apply _ _
  have hv : segπ₀ A v = (1, b) := Equiv.apply_symm_apply _ _
  have huv : segπ₀ A (m₂ u v) = (a, b) := by rw [hs, hu, hv, h1r, h1l]
  rw [π₀_mul_spec A huv, hf, ← π₀_mul_spec A hu, ← π₀_mul_spec A hv, mul_one, one_mul]

/-- **Grouplikeness from a compatible unital operation with right inverses.** -/
theorem isGrouplike_of_hom (m₁ : (lev A 1).π₀ → (lev A 1).π₀ → (lev A 1).π₀)
    (m₂ : (lev A 2).π₀ → (lev A 2).π₀ → (lev A 2).π₀)
    (h1l : ∀ a, m₁ 1 a = a) (h1r : ∀ a, m₁ a 1 = a) (hinv : ∀ a, ∃ b, m₁ a b = 1)
    (hp : ∀ (i : Fin 2) (u v : (lev A 2).π₀),
      SSet.mapπ₀ (projMap A i) (m₂ u v) =
        m₁ (SSet.mapπ₀ (projMap A i) u) (SSet.mapπ₀ (projMap A i) v))
    (hf : ∀ u v : (lev A 2).π₀,
      SSet.mapπ₀ (mulMap A) (m₂ u v) = m₁ (SSet.mapπ₀ (mulMap A) u) (SSet.mapπ₀ (mulMap A) v)) :
    IsGrouplike A :=
  isGrouplike_of_pi0 A fun a => by
    obtain ⟨b, hb⟩ := hinv a
    exact ⟨b, (pMul_eq_of_hom A m₁ m₂ h1l h1r hp hf a b).trans hb⟩

/-- **Transport of the criterion along bijections.** If `π₀ A(𝟏)` and `π₀ A(𝟐)` are identified
with groups `G₁`, `G₂` by bijections `e₁`, `e₂` carrying the basepoint component to `1` and
intertwining `π₀ A(p₀)`, `π₀ A(p₁)`, `π₀ A(fold)` with group homomorphisms, then `A` is
grouplike. -/
theorem isGrouplike_of_groups {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e₁ : (lev A 1).π₀ ≃ G₁) (e₂ : (lev A 2).π₀ ≃ G₂) (h1 : e₁ 1 = 1)
    (φ : Fin 2 → G₂ →* G₁) (ψ : G₂ →* G₁)
    (hφ : ∀ i u, e₁ (SSet.mapπ₀ (projMap A i) u) = φ i (e₂ u))
    (hψ : ∀ u, e₁ (SSet.mapπ₀ (mulMap A) u) = ψ (e₂ u)) : IsGrouplike A := by
  have h1' : e₁.symm 1 = 1 := by rw [← h1, Equiv.symm_apply_apply]
  refine isGrouplike_of_hom A (fun a b => e₁.symm (e₁ a * e₁ b))
    (fun u v => e₂.symm (e₂ u * e₂ v)) (fun a => ?_) (fun a => ?_) (fun a => ?_)
    (fun i u v => ?_) (fun u v => ?_)
  · rw [h1, one_mul, Equiv.symm_apply_apply]
  · rw [h1, mul_one, Equiv.symm_apply_apply]
  · exact ⟨e₁.symm (e₁ a)⁻¹, by rw [Equiv.apply_symm_apply, mul_inv_cancel, h1']⟩
  · apply e₁.injective
    rw [hφ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, map_mul, hφ, hφ]
  · apply e₁.injective
    rw [hψ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, map_mul, hψ, hψ]

end EH

end StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification
