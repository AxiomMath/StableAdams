module

public import StableAdams.CategoryTheory.Sites.Hypercover.FromSimplicialObject

/- Adapted from the Stacks Project Lean formalization (AxiomMath/stacks-project, revision
   cb8adde2807a287278af6fc53e566f57d64789a2), the `Augmentation` section of
   `StacksDraft/CategoryTheory/Sites/Simplicial/HypercoveringBySimplicialObject.lean`. -/

/-!
# Hypercovering augmentations of a simplicial object of a site

An augmentation `a : U ⟶ X` of a simplicial object `U` of a site given by a pretopology is a
hypercovering of `X` in `C` (Stacks 09X8) when `{U₀ ⟶ X}`, `{U₁ ⟶ U₀ ×_X U₀}` and
`{U_{n+1} ⟶ (cosk_n sk_n U)_{n+1}}` (`n ≥ 1`) are coverings. This is equivalent to the
associated simplicial semi-representable object being a hypercovering (Stacks 0GM9).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe w v u

namespace Stacks.CategoryTheory.Hypercovering

/-! ### Hypercovering augmentations -/

section Augmentation

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {X : C}

/-- **Stacks 09X8.** An augmentation `a : U ⟶ X` of a simplicial object `U` of the site given by
the pretopology `J` is a *hypercovering of `X` in `C`* when `{U₀ ⟶ X}` is a covering, the
canonical morphism `U₁ ⟶ U₀ ×_X U₀` generates a covering, and the canonical morphism
`U_{n+1} ⟶ (cosk_n sk_n U)_{n+1}` generates a covering for every `n ≥ 1`, the coskeleton being
formed in the slice category `C/X`. -/
@[stacks 09X8 "the definition of the section: an augmentation of a simplicial object of the site \
is a hypercovering of `X` in `C` when the three displayed families are coverings"]
def IsHypercoveringAugmentation (J : Pretopology C) (U : SimplicialObject C)
    (a : U ⟶ (SimplicialObject.const C).obj X) : Prop :=
  Presieve.singleton (a.app (op ⦋0⦌)) ∈ J X ∧
    Presieve.singleton (oneSimplexToFiberProduct U a) ∈
      J (pullback (a.app (op ⦋0⦌)) (a.app (op ⦋0⦌))) ∧
    ∀ n : ℕ, 1 ≤ n → Presieve.singleton (matchingMap U a n) ∈
      J ((((SimplicialObject.cosk n).obj (Over.lift U a)).obj (op ⦋n + 1⦌)).left)

variable (J : Pretopology C) (U : SimplicialObject C)
  (a : U ⟶ (SimplicialObject.const C).obj X)

/-- An augmentation is a hypercovering of `X` in `C` exactly when the simplicial
semi-representable object `n ↦ {U_n ⟶ X}` over `X` that it determines is a hypercovering of `X`
in the sense of Stacks 01G5. This is the characterization of Stacks 0GM9. -/
theorem isHypercoveringAugmentation_iff_isHypercovering :
    IsHypercoveringAugmentation J U a ↔
      IsHypercovering J (associatedSimplicialObject.{w} U a) :=
  (isHypercovering_associatedSimplicialObject_iff U a J).symm

end Augmentation

end Stacks.CategoryTheory.Hypercovering

end
