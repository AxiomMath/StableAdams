module

public import StableAdams.AlgebraicTopology.Completion.AffineResolution.HomologyDetection
public import StableAdams.CategoryTheory.Monad.CosimplicialResolution
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Auxiliary definitions for the second matching fibre of the affine resolution

* `G1 R X`: the simplicial module `V (A_R X)`, where `A_R X = pw (simplicialMonad R) 1 X` is the
  first level of the affine resolution of a simplicial set `X`;
* `mapDomain_eq_zero_iff_of_injective`: the pushforward of finitely supported functions along an
  injective map has trivial kernel.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Growth

open StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.MonadResolution

variable {R : Type u} [CommRing R]

/-! ### The module `V (A X)` -/

section Split

variable (R) (X : SSet.{u})

/-- `G₁ = V (A_R X)`. -/
abbrev G1 : SimplicialObject (ModuleCat.{u} R) := V R (pw (simplicialMonad R) 1 X)

end Split

/-! ### Pushforward along an injective map -/

section Codeg

variable (X : SSet.{u}) (x₀ : X _⦋0⦌)

lemma mapDomain_eq_zero_iff_of_injective {α β : Type u} {f : α → β}
    (hf : Function.Injective f) (w : α →₀ R) : mapDomain f w = 0 ↔ w = 0 :=
  ⟨fun h => mapDomain_injective hf (h.trans mapDomain_zero.symm), fun h => by
    rw [h, mapDomain_zero]⟩

end Codeg

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Growth
