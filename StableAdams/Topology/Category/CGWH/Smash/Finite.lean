module

public import StableAdams.Topology.Category.CGWH.Smash.Sphere
import all Mathlib.Topology.Compactness.CompactlyCoherentSpace
import all Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The finite based smash on the k-product
-/

open Topology CompactCoherentification

namespace StableAdams.AlgebraicPermutativeCategories

universe u

variable {ι : Type} (X : ι → Type u) [∀ i, TopologicalSpace (X i)] (x₀ : ∀ i, X i)

/-- The k-product `𝐤(∏ᵢ Xᵢ)`. -/
abbrev KProd : Type u := 𝐤(∀ i, X i)

/-- The smash relation on the k-product. -/
noncomputable def kSmashSetoid : Setoid (KProd X) := (smashSetoid X x₀).comap (CompactCoherentification.mk _).symm

/-- The finite based smash: the quotient of the k-product by the tuples with a basepoint
coordinate. -/
abbrev KSmash : Type u := Quotient (kSmashSetoid X x₀)

/-- The class of a tuple in the smash. -/
noncomputable def KSmash.mk (a : ∀ i, X i) : KSmash X x₀ := Quotient.mk _ (CompactCoherentification.mk _ a)

/-- When the ordinary product is compactly coherent,
the k-product smash is the ordinary quotient smash, by the identity of underlying tuples. -/
@[no_expose] noncomputable def kSmashHomeomorph [CompactlyCoherentSpace (∀ i, X i)] : KSmash X x₀ ≃ₜ FinSmash X x₀ where
  toFun := Quotient.map' (CompactCoherentification.mk _).symm fun _ _ h => h
  invFun := Quotient.map' (CompactCoherentification.mk _) fun _ _ h => h
  left_inv q := by induction q using Quotient.ind; rfl
  right_inv q := by induction q using Quotient.ind; rfl
  continuous_toFun := continuous_mk_symm.quotient_map' _
  continuous_invFun := continuous_mk.quotient_map' _

lemma kSmashHomeomorph_mk [CompactlyCoherentSpace (∀ i, X i)] (a : ∀ i, X i) :
    kSmashHomeomorph X x₀ (KSmash.mk X x₀ a) = Quotient.mk _ a := (rfl)

end StableAdams.AlgebraicPermutativeCategories
