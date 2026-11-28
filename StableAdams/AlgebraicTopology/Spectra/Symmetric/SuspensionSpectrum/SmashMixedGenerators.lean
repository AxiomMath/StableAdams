module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Naturality
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `μ : F₀A ∧_𝕊 F₀B ≅ F₀(A ∧ B)` as a composite of free-module isomorphisms

`freeSmashIso_eq`: `freeSmashIso 0 A B` is the composite of `relFreeIso`, `freeRtModIso` and the
image of `freeTensorIso 0 0 A B` under `freeModuleFunctor`, with its free-module factors written
as free modules.
-/

open CategoryTheory MonoidalCategory Limits BraidedCategory

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim
open scoped DayFunctor

local notation "𝕊" => SymmetricSequence.sphere

/-- `freeSmashIso 0 A B` with its free-module factors written as free modules. -/
lemma freeSmashIso_eq (A B : PointedSSet.{0}) : freeSmashIso 0 A B =
    relFreeIso 𝕊 (freeModule 𝕊 ((seqFree 0).obj A)) ((seqFree 0).obj B) ≪≫
      freeRtModIso 𝕊 ((seqFree 0).obj A) ((seqFree 0).obj B) ≪≫
        (freeModuleFunctor 𝕊).mapIso (freeTensorIso 0 0 A B) :=
  rfl

end StableAdams.SectionedFibrationClassification.SymSp
