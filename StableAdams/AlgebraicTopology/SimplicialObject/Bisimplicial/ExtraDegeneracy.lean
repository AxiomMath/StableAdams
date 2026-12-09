module

public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.SimplicialHomotopyCylinder
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Extra degeneracies give weak equivalences, objectwise and on diagonals


* `weak_hom_of_extraDegeneracy`: the augmentation `X → const X_{-1}` of an augmented simplicial set
  with an extra degeneracy is a weak equivalence: the extra degeneracy gives the combinatorial
  homotopy `s ∘ ε ≃ 1`, converted to a cylinder (`MonadicBarRectification.Cyl`), so `s ∘ ε` is weak, and `ε` is
  a retract of `s ∘ ε` (as `ε s = 1`);
* `weak_diag_of_extraDegeneracy`: for an augmented simplicial object `E` in simplicial sets
  (the outer direction) with an extra degeneracy, the diagonal of the augmentation
  `diag E → E_{-1}` is a weak equivalence (each inner column is contracted, then diagonal
  invariance).
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.Cyl

open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

/-- **The augmentation of an augmented simplicial set with an extra degeneracy is weak.** -/
theorem weak_hom_of_extraDegeneracy (E : SimplicialObject.Augmented (Type u))
    (ed : E.ExtraDegeneracy) : SSetW.IsWeakEquivalence E.hom := by
  have h1 : SSetW.IsWeakEquivalence (E.hom ≫ ed.section_) :=
    (weak_iff_of_combHomotopy ed.homotopy).2 (SSetW.isWeakEquivalence_id _)
  have hr : RetractArrow E.hom (E.hom ≫ ed.section_) :=
    { i := Arrow.homMk (𝟙 E.left) ed.section_ (Category.id_comp _)
      r := Arrow.homMk (𝟙 E.left) E.hom (by
        change 𝟙 _ ≫ E.hom = (E.hom ≫ ed.section_) ≫ E.hom
        rw [Category.id_comp, Category.assoc, ed.section_comp_hom, Category.comp_id])
      retract := Arrow.hom_ext _ _ (Category.comp_id _) ed.section_comp_hom }
  exact SSetW.weakEquivalences.of_retract hr h1

/-- The diagonal of a constant bisimplicial set. -/
def diagConstIso (Z : SSet.{u}) : diag.obj ((SimplicialObject.const SSet.{u}).obj Z) ≅ Z :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun θ => by
    change (𝟙 _ ≫ Z.map θ) ≫ 𝟙 _ = 𝟙 _ ≫ Z.map θ
    simp

/-- **The diagonal of an augmentation with an extra degeneracy is weak.** -/
theorem weak_diag_of_extraDegeneracy (E : SimplicialObject.Augmented SSet.{u})
    (ed : E.ExtraDegeneracy) :
    SSetW.IsWeakEquivalence (diag.map E.hom ≫ (diagConstIso E.right).hom) := by
  refine SSetW.IsWeakEquivalence.comp ?_ (SSetW.isWeakEquivalence_of_isIso _)
  refine Diagonal.diag_weakEquivalence_of_levelwise_inner E.hom fun k => ?_
  have := weak_hom_of_extraDegeneracy
    (((SimplicialObject.Augmented.whiskering SSet.{u} (Type u)).obj
      ((evaluation SimplexCategoryᵒᵖ (Type u)).obj k)).obj E)
    (ed.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj k))
  exact this

end StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.Cyl
