module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.LadderHomotopy
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.AugmentationLevelwise
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Cylinder
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comma-nerve weak-equivalence criterion (Theorem A for nerves)

Let `F : A ⥤ B` be a functor of small categories (objects and arrows in `Type u`; the categories
may be empty). For `b : B`, `F ↓ b` is Mathlib's `CostructuredArrow F b`: objects
`(a, u : F a ⟶ b)`, arrows `h : a ⟶ a'` with `F h ≫ u' = u`. If every `N(F ↓ b) ⟶ Δ[0]` is a weak
equivalence (`SSetW.IsWeakEquivalence`: geometric realization is a weak homotopy equivalence),
then `N F : N A ⟶ N B` is a weak equivalence.

Proof: the bisimplicial set `W F` of triples
`(a₀ → ⋯ → a_p, u : F(a_p) ⟶ b₀, b₀ → ⋯ → b_q)` has augmentations `v : W ⟶ c(N A)` and
`w : W ⟶ c(N B)`. Each row is a disjoint union of nerves `N(F(a_p) ↓ B)` (initial object
`(F(a_p), 1)`), each column a disjoint union of nerves `N(F ↓ b₀)` (weakly contractible by
hypothesis); coproducts of weak equivalences are weak, so the diagonal theorem makes `diag v` and
`diag w` weak. The ladder homotopy connects `N F ∘ diag v` with `diag w`; cylinder invariance and
two-out-of-three finish.
-/

open CategoryTheory Limits Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace CommaNerve

open SimplicialModel StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Bisimplicial SSet

/-- For a functor `F : A ⥤ B` of small
categories (possibly empty), if `N(F ↓ b) ⟶ Δ[0]` is a weak equivalence for every `b : B`, then
`N F : N A ⟶ N B` is a weak equivalence. -/
theorem comma_nerve_weak_equivalence_criterion {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B)
    (hF : ∀ b : B,
      SSetW.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (nerve (CostructuredArrow F b)))) :
    SSetW.IsWeakEquivalence (nerveMap F) := by
  have hv : SSetW.IsWeakEquivalence (diag.map (augV F) ≫ (diagConstNA (A := A)).hom) :=
    (Diagonal.diag_weakEquivalence_of_levelwise_inner (augV F) (isWeakEquivalence_augV_app F)).comp
      (SSetW.isWeakEquivalence_of_isIso _)
  have hw : SSetW.IsWeakEquivalence (diag.map (augW F) ≫ (diagConstNB (B := B)).hom) :=
    (Diagonal.diag_weakEquivalence_of_levelwise (augW F) (isWeakEquivalence_augW_app F hF)).comp
      (SSetW.isWeakEquivalence_of_isIso _)
  have h := (weakEquivalence_iff_of_homotopy_of_eq (homot F) (ι₀_homot F) (ι₁_homot F)).2 hw
  exact SSetW.IsWeakEquivalence.of_comp_right hv h

end CommaNerve

end StableAdams.ArithmeticFractureSquare
