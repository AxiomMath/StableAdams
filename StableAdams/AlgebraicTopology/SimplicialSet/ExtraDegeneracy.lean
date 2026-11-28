module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.ExtraDegeneracyContraction
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.DiagonalWeakEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Augmented simplicial sets with an extra degeneracy

* `augQ_map`: the realized augmentation `augQ` commutes with morphisms of augmented simplicial
  spaces;
* `isWeak_map_of_extraDegeneracy`: a morphism `η` of augmented simplicial spaces between two
  objects that both carry an extra degeneracy, with `η.right` a weak equivalence, realizes to a
  weak equivalence `Q(η.left)`;
* **`isWeak_hom_of_extraDegeneracy`**: for an augmented simplicial set `X` (in `Type u`) with an
  extra degeneracy (Mathlib `SimplicialObject.Augmented.ExtraDegeneracy`), the augmentation
  `X.hom : X.left ⟶ const X.right` is a weak equivalence of simplicial sets. The proof views `X`
  levelwise as the constant simplicial sets `const X_n`, realizes, applies the coend contraction
  `ExtraContraction.isWeak_augQ_of_extraDegeneracy` to both `X` and the constant augmented object,
  and passes to the diagonal by `DiagonalWE.isWeak_diag_of_isWeak_Qmap`.

The base `X.right` is an arbitrary type, possibly empty; the extra degeneracy provides the section.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace SSetExtra

open StableAdams.SimplicialSpaceRealization StableAdams.GammaSpaceHomotopyTheory.Bisimplicial AugRealization ExtraContraction

/-- **`augQ` is natural in morphisms of augmented simplicial spaces.** -/
lemma augQ_map {X X' : SimplicialObject.Augmented TopCat.{u}} (η : X ⟶ X') (x : Q X.left) :
    augQ (εc X') (map η.left x) = η.right (augQ (εc X) x) := by
  obtain ⟨n, z, t, rfl⟩ := mk_surjective x
  have := ConcreteCategory.congr_hom (congrArg (fun f => NatTrans.app f (op n)) η.w) z
  exact this

/-- **Weak equivalences between augmented simplicial spaces with extra degeneracies.** -/
theorem isWeak_map_of_extraDegeneracy {X X' : SimplicialObject.Augmented TopCat.{u}} (η : X ⟶ X')
    (ed : SimplicialObject.Augmented.ExtraDegeneracy X)
    (ed' : SimplicialObject.Augmented.ExtraDegeneracy X')
    (hr : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence η.right.hom) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (map η.left) := by
  have h1 : (augQ (εc X')).comp (map η.left) = η.right.hom.comp (augQ (εc X)) :=
    ContinuousMap.ext fun x => augQ_map η x
  have h2 : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence ((augQ (εc X')).comp (map η.left)) := by
    rw [h1]
    exact hr.comp (isWeak_augQ_of_extraDegeneracy ed)
  exact (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.comp_iff_left
    (isWeak_augQ_of_extraDegeneracy ed')).1 h2

/-- The functor `S ↦ |const S|`. -/
abbrev F : Type u ⥤ TopCat.{u} := Functor.const SimplexCategoryᵒᵖ ⋙ SSet.toTop

variable (X : SimplicialObject.Augmented (Type u))

/-- The augmentation as a morphism to the constant augmented simplicial set. -/
def toConst : X ⟶ SimplicialObject.Augmented.const.obj X.right where
  left := X.hom
  right := 𝟙 _
  w := by
    ext n x
    rfl

/-- The levelwise-constant bisimplicial set `p ↦ const X_p`. -/
abbrev KX : BisSet.{u} := X.left ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The bisimplicial set constant at `X.right`. -/
abbrev KC : BisSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj X.right ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The bisimplicial augmentation. -/
abbrev φX : KX X ⟶ KC X := Functor.whiskerRight X.hom (Functor.const SimplexCategoryᵒᵖ)

/-- `diag (p ↦ const X_p) ≅ X.left`. -/
def diagKX : diag.obj (KX X) ≅ X.left :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {k k'} θ => by
    ext x
    rfl)

/-- `diag` of the constant bisimplicial set is the constant simplicial set. -/
def diagKC : diag.obj (KC X) ≅ (SimplicialObject.const (Type u)).obj X.right :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {k k'} θ => by
    ext x
    rfl)

variable {X}

/-- **An augmented simplicial set with an extra degeneracy is weakly equivalent to its base.** -/
theorem isWeak_hom_of_extraDegeneracy (ed : SimplicialObject.Augmented.ExtraDegeneracy X) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence X.hom := by
  have hQ := isWeak_map_of_extraDegeneracy (((SimplicialObject.Augmented.whiskering _ _).obj F).map
      (toConst X)) (ed.map F) ((SimplicialObject.Augmented.ExtraDegeneracy.const X.right).map F) (by
    change StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (F.map (𝟙 X.right)).hom
    rw [CategoryTheory.Functor.map_id]
    exact isWeak_of_homeomorph (Homeomorph.refl _))
  have hD : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (diag.map (φX X)) :=
    DiagonalWE.isWeak_diag_of_isWeak_Qmap (φX X) hQ
  exact DiagonalWE.isWeak_of_iso_conj (diag.map (φX X)) X.hom (diagKX X).symm (diagKC X).symm
    (by ext k x; rfl) hD

end SSetExtra

end StableAdams.EtaleHomotopyType
