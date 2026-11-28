module

import all Mathlib.AlgebraicTopology.SingularSet
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Closed
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.RealizedStructureMap
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial evaluation of pointed mapping complexes

For pointed simplicial sets `L, X` (`StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet`):

* `evS L X : Map_*(L, X) × L ⟶ X`, `(φ, a) ↦ φ(a)`: the braiding, the product-to-smash quotient
  `smashProj` and the right component of the closed-structure evaluation `ihom.ev`;
* **`evS_pre`**: naturality in the *source*: precomposition `Map_*(d, X)` (`MonoidalClosed.pre d`)
  followed by evaluation equals evaluation after `d` (Mathlib `id_tensor_pre_app_comp_ev`);
* **`evS_post`**: naturality in the target `X`.

This is the free-evaluation/precomposition comparison at the simplicial level; realized through the
compact product homeomorphism it gives the topological evaluation used for `d_s` and `a_s`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

noncomputable section

lemma smashProj_whiskerRight {L L' : PointedSSet.{0}} (f : L' ⟶ L) (M : PointedSSet.{0}) :
    (f.right ▷ M.right) ≫ PointedSSet.smashProj L M =
      PointedSSet.smashProj L' M ≫ (f ▷ M).right := by
  ext n z; exact rfl

lemma smashProj_whiskerLeft (L : PointedSSet.{0}) {M M' : PointedSSet.{0}} (g : M ⟶ M') :
    (L.right ◁ g.right) ≫ PointedSSet.smashProj L M' =
      PointedSSet.smashProj L M ≫ (L ◁ g).right := by
  ext n z; exact rfl

/-- **The simplicial evaluation** `Map_*(L, X) × L ⟶ X`. -/
def evS (L X : PointedSSet.{0}) : ((ihom L).obj X).right ⊗ L.right ⟶ X.right :=
  (β_ _ _).hom ≫ PointedSSet.smashProj L ((ihom L).obj X) ≫ ((ihom.ev L).app X).right

/-- **Naturality of the evaluation in the source.** -/
theorem evS_pre {L L' : PointedSSet.{0}} (d : L' ⟶ L) (X : PointedSSet.{0}) :
    (((pre d).app X).right ▷ L'.right) ≫ evS L' X =
      (((ihom L).obj X).right ◁ d.right) ≫ evS L X := by
  have h := congrArg CommaMorphism.right (id_tensor_pre_app_comp_ev d X)
  simp only [Under.comp_right] at h
  simp only [evS]
  rw [BraidedCategory.braiding_naturality_left_assoc, ← Category.assoc
    (L'.right ◁ ((pre d).app X).right), smashProj_whiskerLeft, Category.assoc, h,
    BraidedCategory.braiding_naturality_right_assoc, ← Category.assoc (d.right ▷ _),
    smashProj_whiskerRight, Category.assoc]

/-- Naturality of the evaluation in the target. -/
theorem evS_post (L : PointedSSet.{0}) {X X' : PointedSSet.{0}} (g : X ⟶ X') :
    (((ihom L).map g).right ▷ L.right) ≫ evS L X' = evS L X ≫ g.right := by
  have h := congrArg CommaMorphism.right (ihom.ev_naturality L g)
  simp only [Under.comp_right] at h
  simp only [evS]
  rw [BraidedCategory.braiding_naturality_left_assoc, ← Category.assoc
    (L.right ◁ ((ihom L).map g).right), smashProj_whiskerLeft, Category.assoc, h]
  simp only [Category.assoc]

/-! ### Realization -/

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

lemma coordEquiv_symm_naturality {K M K' M' : SSet.{0}} (f : K ⟶ K') (g : M ⟶ M') (p : |K| × |M|) :
    (coordEquiv K' M').symm (Prod.map (SSet.toTop.map f) (SSet.toTop.map g) p) =
      SSet.toTop.map (f ⊗ₘ g) ((coordEquiv K M).symm p) := by
  apply (coordEquiv K' M').injective
  rw [Equiv.apply_symm_apply, coordEquiv_apply, coord_naturality, ← coordEquiv_apply,
    Equiv.apply_symm_apply]

/-- **The realized evaluation** `|Map_*(L, X)| → C(|L|, |X|)`, `z ↦ (a ↦ |evS| (z, a))`. -/
def realEv (L X : PointedSSet.{0}) [CompactSpace |L.right|] [T2Space |L.right|] :
    C(|((ihom L).obj X).right|, C(|L.right|, |X.right|)) :=
  ContinuousMap.curry ⟨fun p => SSet.toTop.map (evS L X) ((productHomeoOfCompact _ _).symm p),
    (SSet.toTop.map (evS L X)).hom.continuous.comp (productHomeoOfCompact _ _).symm.continuous⟩

lemma realEv_apply (L X : PointedSSet.{0}) [CompactSpace |L.right|] [T2Space |L.right|]
    (z : |((ihom L).obj X).right|) (a : |L.right|) :
    realEv L X z a = SSet.toTop.map (evS L X) ((coordEquiv _ _).symm (z, a)) := rfl

/-- **The realized precomposition square**: `ev_{L'}(|Map_*(d, X)| z) = ev_L(z) ∘ |d|`. -/
theorem realEv_pre {L L' : PointedSSet.{0}} [CompactSpace |L.right|] [T2Space |L.right|]
    [CompactSpace |L'.right|] [T2Space |L'.right|] (d : L' ⟶ L) (X : PointedSSet.{0})
    (z : |((ihom L).obj X).right|) (a : |L'.right|) :
    realEv L' X (SSet.toTop.map ((pre d).app X).right z) a =
      realEv L X z (SSet.toTop.map d.right a) := by
  rw [realEv_apply, realEv_apply]
  have e1 : ((SSet.toTop.map ((pre d).app X).right z, a) : _ × _) =
      Prod.map (SSet.toTop.map ((pre d).app X).right) (SSet.toTop.map (𝟙 _)) (z, a) := by
    simp
  have e2 : ((z, SSet.toTop.map d.right a) : _ × _) =
      Prod.map (SSet.toTop.map (𝟙 _)) (SSet.toTop.map d.right) (z, a) := by
    simp
  rw [e1, e2, coordEquiv_symm_naturality, coordEquiv_symm_naturality,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, tensorHom_id, id_tensorHom, evS_pre]

end

end StableAdams.ConnectiveComplexKTheory.SymStab
