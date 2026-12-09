module

public import StableAdams.CategoryTheory.Sites.Hypercover.CoveringPermanence
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Naturality of `M_{k+1} T = Hom(∂Δ[k+1], T)₀` in the simplicial object `T`

The Stacks Project formalization identifies the matching object `(cosk_k T)_{k+1}` with the object
representing `X ↦ Mor(∂Δ[k+1], T(X))` (`representableByBoundarySucc`), and proves naturality in
`X`. Here: for `w : W ⟶ B`, the map of matching objects induced by `w` corresponds to
postcomposition with `w(X) : W(X) ⟶ B(X)` (`representableByBoundarySucc_naturality`).
-/

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open Stacks.CategoryTheory.Hypercovering

namespace StableAdams.EtaleHomotopyType

variable {D : Type u} [Category.{v} D] (k : ℕ)
  [∀ F : (SimplexCategory.Truncated k)ᵒᵖ ⥤ D,
    (SimplexCategory.Truncated.inclusion k).op.HasPointwiseRightKanExtension F]
  {W B : SimplicialObject D} (w : W ⟶ B)

lemma matchingCoyonedaCounit_naturality_left (X : D) :
    Functor.whiskerLeft (SimplexCategory.Truncated.inclusion k).op
        (Functor.whiskerRight ((SimplicialObject.cosk k).map w) (coyoneda.obj (op X))) ≫
      matchingCoyonedaCounit B k X =
    matchingCoyonedaCounit W k X ≫
      Functor.whiskerRight ((SimplicialObject.truncation k).map w) (coyoneda.obj (op X)) := by
  apply NatTrans.ext
  funext m
  have h := NatTrans.congr_app ((SimplicialObject.coskAdj k).counit.naturality
    ((SimplicialObject.truncation k).map w)) m
  simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, NatTrans.comp_app,
    Functor.id_map] at h
  rw [NatTrans.comp_app, NatTrans.comp_app]
  dsimp only [matchingCoyonedaCounit]
  erw [NatTrans.comp_app, NatTrans.comp_app]
  simp only [Functor.associator_inv_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  ext g
  simp
  exact congrArg (g ≫ ·) h

/-- **Naturality of `matchingSkeletonHomEquiv` in the simplicial object.** -/
theorem matchingSkeletonHomEquiv_naturality (X : D)
    (μ : X ⟶ ((SimplicialObject.cosk k).obj W).obj (op ⦋k + 1⦌)) :
    matchingSkeletonHomEquiv B k X (μ ≫ ((SimplicialObject.cosk k).map w).app (op ⦋k + 1⦌)) =
      matchingSkeletonHomEquiv W k X μ ≫ Functor.whiskerRight w (coyoneda.obj (op X)) := by
  have hy : SSet.yonedaEquiv.symm (μ ≫ ((SimplicialObject.cosk k).map w).app (op ⦋k + 1⦌)) =
      SSet.yonedaEquiv.symm μ ≫
        Functor.whiskerRight ((SimplicialObject.cosk k).map w) (coyoneda.obj (op X)) := by
    rw [SSet.yonedaEquiv_symm_comp]
    rfl
  refine Eq.trans (congrArg ((SSet.skAdj k).homEquiv
    ((SSet.truncation k).obj (Δ[k + 1] : SSet.{v}))
    (B ⋙ coyoneda.obj (op X))).symm ?_)
    ((SSet.skAdj k).homEquiv_naturality_right_symm _ _)
  change Functor.homEquivOfIsRightKanExtension _ (matchingCoyonedaCounit B k X) Δ[k + 1]
    (SSet.yonedaEquiv.symm (μ ≫ ((SimplicialObject.cosk k).map w).app (op ⦋k + 1⦌))) = _
  rw [hy]
  exact rightKanHomEquiv_naturality_right (matchingCoyonedaCounit_naturality_left k w X) _ _

/-- **Naturality of `representableByBoundarySucc` in the simplicial object.** -/
theorem representableByBoundarySucc_naturality (X : D)
    (μ : X ⟶ ((SimplicialObject.cosk k).obj W).obj (op ⦋k + 1⦌)) :
    (representableByBoundarySucc B k).homEquiv
        (μ ≫ ((SimplicialObject.cosk k).map w).app (op ⦋k + 1⦌)) =
      (representableByBoundarySucc W k).homEquiv μ ≫
        Functor.whiskerRight w (coyoneda.obj (op X)) := by
  change (SSet.skObjStdSimplexIsoBoundary.{v} k).inv ≫ matchingSkeletonHomEquiv B k X _ =
    ((SSet.skObjStdSimplexIsoBoundary.{v} k).inv ≫ matchingSkeletonHomEquiv W k X μ) ≫ _
  rw [matchingSkeletonHomEquiv_naturality, Category.assoc]

end StableAdams.EtaleHomotopyType
