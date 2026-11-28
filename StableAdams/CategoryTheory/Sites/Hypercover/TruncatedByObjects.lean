module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.Existence

/- Adapted from the Stacks Project Lean formalization (AxiomMath/stacks-project, revision
   cb8adde2807a287278af6fc53e566f57d64789a2), file `StacksDraft/CategoryTheory/Sites/Hypercovering/Objects.lean`. -/

/-!
# The truncated coskeleton unit

For `n ≤ M`, `CategoryTheory.SimplicialObject.Truncated.truncCoskUnit` is the canonical
morphism from an `M`-truncated simplicial object `Y` to the `M`-truncation of the `n`-th
coskeleton of the `n`-truncation of `Y`, the truncated avatar of the unit of the
truncation–coskeleton adjunction. It is obtained from the universal property of `sk_M cosk_n U`
as a right Kan extension of `U` along the inclusion of truncated simplex categories
(`isRightKanExtension_truncation_cosk`).

## Main results

* `CategoryTheory.SimplicialObject.Truncated.truncCoskUnit_eq` and
  `truncCoskUnit_app_eq_coskAdj_unit_app`: on the `M`-truncation of a genuine simplicial object
  `K`, the truncated canonical morphism is the `M`-truncation of the unit
  `K ⟶ cosk_n sk_n K`, hence agrees with it in degree `n + 1`.

## Implementation notes

The restriction of a pointwise right Kan extension along a composite
(`isRightKanExtension_restrict_comp`) is reproved here rather than reused: the corresponding
statement in `StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.Basic` is `private`.
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open CategoryTheory.SimplicialObject

namespace CategoryTheory.SimplicialObject.Truncated

section Restrict

variable {A B D H : Type*} [Category A] [Category B] [Category D] [Category H]

/-- If `L₂` is fully faithful and `Z` is a right Kan extension of `F` along `L₁ ⋙ L₂`, then
`L₂ ⋙ Z` is a right Kan extension of `F` along `L₁`, with the same structure map. -/
theorem isRightKanExtension_restrict_comp (L₁ : A ⥤ B) (L₂ : B ⥤ D) [L₂.Full] [L₂.Faithful]
    {F : A ⥤ H} (Z : D ⥤ H) (α : (L₁ ⋙ L₂) ⋙ Z ⟶ F)
    [(L₁ ⋙ L₂).HasPointwiseRightKanExtension F] [Z.IsRightKanExtension α] :
    (L₂ ⋙ Z).IsRightKanExtension (L := L₁) α :=
  Functor.RightExtension.IsPointwiseRightKanExtension.isRightKanExtension
    (E := Functor.RightExtension.mk (L := L₁) (L₂ ⋙ Z) α) fun Y ↦
      restrictIsPointwiseRightKanExtensionAt (Functor.RightExtension.mk Z α) Y
        (Functor.isPointwiseRightKanExtensionOfIsRightKanExtension Z α _)

end Restrict

variable {C : Type u} [Category.{v} C]
  [∀ (k : ℕ) (F : (SimplexCategory.Truncated k)ᵒᵖ ⥤ C),
    (SimplexCategory.Truncated.inclusion k).op.HasPointwiseRightKanExtension F]

/-- The inclusion `(Δ_{≤n} ⊆ Δ)ᵒᵖ` is the composite of `(Δ_{≤n} ⊆ Δ_{≤M})ᵒᵖ` and
`(Δ_{≤M} ⊆ Δ)ᵒᵖ`, so the coskeleton hypothesis at level `n` provides pointwise right Kan
extensions along that composite. -/
theorem hasPointwiseRightKanExtension_incl_comp {n M : ℕ} (h : n ≤ M)
    (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C) :
    ((SimplexCategory.Truncated.incl n M h).op ⋙
      (SimplexCategory.Truncated.inclusion M).op).HasPointwiseRightKanExtension F :=
  inferInstanceAs ((SimplexCategory.Truncated.inclusion n).op.HasPointwiseRightKanExtension F)

/-- For `n ≤ M`, the `M`-truncation `sk_M cosk_n U` of the `n`-th coskeleton of an `n`-truncated
simplicial object `U` is a right Kan extension of `U` along the inclusion of truncated simplex
categories, with structure map the counit of `cosk_n`. -/
theorem isRightKanExtension_truncation_cosk {n M : ℕ} (h : n ≤ M)
    (U : SimplicialObject.Truncated C n) :
    ((Truncated.cosk n ⋙ truncation M).obj U).IsRightKanExtension
      (L := (SimplexCategory.Truncated.incl n M h).op) (F := U)
      ((SimplexCategory.Truncated.inclusion n).op.ranCounit.app U) :=
  have := hasPointwiseRightKanExtension_incl_comp (C := C) h U
  have : ((Truncated.cosk n).obj U).IsRightKanExtension
      (L := (SimplexCategory.Truncated.incl n M h).op ⋙
        (SimplexCategory.Truncated.inclusion M).op)
      ((SimplexCategory.Truncated.inclusion n).op.ranCounit.app U) :=
    inferInstanceAs ((((SimplexCategory.Truncated.inclusion n).op.ran).obj U).IsRightKanExtension
      ((SimplexCategory.Truncated.inclusion n).op.ranCounit.app U))
  isRightKanExtension_restrict_comp _ _ ((Truncated.cosk n).obj U) _

/-- For `n ≤ M`, the canonical morphism from an `M`-truncated simplicial object `Y` to the
`M`-truncation of the `n`-th coskeleton of the `n`-truncation of `Y`: the unique morphism whose
restriction to the `n`-truncated simplex category is the identity, read through the universal
property of `sk_M cosk_n` as a right Kan extension. -/
noncomputable def truncCoskUnit {n M : ℕ} (h : n ≤ M) (Y : SimplicialObject.Truncated C M) :
    Y ⟶ (Truncated.cosk n ⋙ truncation M).obj ((Truncated.trunc C M n h).obj Y) :=
  have := isRightKanExtension_truncation_cosk h ((Truncated.trunc C M n h).obj Y)
  Functor.liftOfIsRightKanExtension
    (L := (SimplexCategory.Truncated.incl n M h).op)
    (F := (Truncated.trunc C M n h).obj Y)
    ((Truncated.cosk n ⋙ truncation M).obj ((Truncated.trunc C M n h).obj Y))
    ((SimplexCategory.Truncated.inclusion n).op.ranCounit.app _) Y (𝟙 _)

/-- On the `M`-truncation of a simplicial object `K`, the canonical morphism `truncCoskUnit` is
the `M`-truncation of the unit `K ⟶ cosk_n sk_n K` of the truncation–coskeleton adjunction. -/
theorem truncCoskUnit_eq {n M : ℕ} (h : n ≤ M) (K : SimplicialObject C) :
    truncCoskUnit h ((truncation M).obj K) = (truncation M).map ((coskAdj n).unit.app K) := by
  have hR := isRightKanExtension_truncation_cosk h
    ((Truncated.trunc C M n h).obj ((truncation M).obj K))
  have h₂ : Functor.whiskerLeft (SimplexCategory.Truncated.incl n M h).op
        ((truncation M).map ((coskAdj n).unit.app K)) ≫
      (SimplexCategory.Truncated.inclusion n).op.ranCounit.app
        ((Truncated.trunc C M n h).obj ((truncation M).obj K)) = 𝟙 _ := by
    ext a
    exact Functor.ranCounit_app_app_ranAdjunction_unit_app_app
      (SimplexCategory.Truncated.inclusion n).op K a
  exact Functor.hom_ext_of_isRightKanExtension _ _ _ _
    ((Functor.liftOfIsRightKanExtension_fac _ _ _ _).trans h₂.symm)

/-- In degree `n + 1`, the canonical morphism `truncCoskUnit` of the `M`-truncation of a
simplicial object `K` is the degree-`n + 1` component of the unit `K ⟶ cosk_n sk_n K`. -/
theorem truncCoskUnit_app_eq_coskAdj_unit_app {n M : ℕ} (h : n ≤ M) (hn : n + 1 ≤ M)
    (K : SimplicialObject C) :
    (truncCoskUnit h ((truncation M).obj K)).app (op ⟨⦋n + 1⦌, hn⟩) =
      ((coskAdj n).unit.app K).app (op ⦋n + 1⦌) :=
  congrArg (fun t ↦ NatTrans.app t (op ⟨⦋n + 1⦌, hn⟩)) (truncCoskUnit_eq h K)

end CategoryTheory.SimplicialObject.Truncated

end
