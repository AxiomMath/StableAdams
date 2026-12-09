module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Basic
import all Mathlib.CategoryTheory.Bicategory.Span.Basic
import all Mathlib.Tactic.CategoryTheory.Coherence.PureCoherence
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import all TauCeti.Topology.PathSpace.Moore
public import StableAdams.Algebra.Category.ModuleCat.ReducedFree.SmashPairing
import StableAdams.Algebra.Category.ModuleCat.ReducedFree.LaxMonoidal
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial

universe u
noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.ArithmeticFractureSquare.ReducedFree StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

variable {R : Type u} [CommRing R]

def simplicialLinearize : PointedSSet.{u} ⥤ PointedSSet.{u} :=
  PointedSSet.toSimplicialPointed ⋙
    (Functor.whiskeringRight _ _ _).obj (linearize (R := R)) ⋙
    PointedSSet.fromSimplicialPointed

abbrev pointedLevel (X : PointedSSet.{u}) (n : SimplexCategoryᵒᵖ) : Pointed.{u} :=
  Pointed.of (X.point n)

theorem simplicialLinearize_obj (X : PointedSSet.{u}) (n : SimplexCategoryᵒᵖ) :
    ((simplicialLinearize (R := R)).obj X).right.obj n = Lmod R (pointedLevel X n) := rfl

@[no_expose] def simplicialPair (X Y : PointedSSet.{u}) :
    (simplicialLinearize (R := R)).obj X ⊗ (simplicialLinearize (R := R)).obj Y ⟶
      (simplicialLinearize (R := R)).obj (X ⊗ Y) :=
  Under.homMk
    { app n := ↾(pairMap (pointedLevel X n) (pointedLevel Y n)).toFun
      naturality n m θ := by
        ext a
        induction a using PointedSSet.smashMk_induction with
        | h a b =>
          exact (pair_natural ((PointedSSet.toSimplicialPointed.obj X).map θ)
            ((PointedSSet.toSimplicialPointed.obj Y).map θ) a b).symm }
    (by
      ext n x
      change pair (pointedLevel X n) (pointedLevel Y n) 0 0 = 0
      rw [map_zero])

theorem simplicialPair_mk (X Y : PointedSSet.{u}) (n : SimplexCategoryᵒᵖ)
    (a : Lmod R (pointedLevel X n)) (b : Lmod R (pointedLevel Y n)) :
    (simplicialPair X Y).right.app n (PointedSSet.smashMk a b) =
      pair (pointedLevel X n) (pointedLevel Y n) a b := (rfl)

def simplicialGenerator : 𝟭 PointedSSet.{u} ⟶ simplicialLinearize (R := R) where
  app X := Under.homMk
    { app n := ↾fun x ↦ e (X := pointedLevel X n) x
      naturality n m θ := by
        ext x
        exact (Lmap_e ((PointedSSet.toSimplicialPointed.obj X).map θ) x).symm }
    (by
      ext n x
      change e (X := pointedLevel X n) (X.hom.app n x) = 0
      rw [PointedSSet.hom_app]
      exact e_point (pointedLevel X n))
  naturality X Y f := by
    ext n x
    exact (Lmap_e ((PointedSSet.toSimplicialPointed.map f).app n) x).symm

theorem pointed_associator (X Y Z : PointedSSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (PointedSSet.toSimplicialPointed.map (α_ X Y Z).hom).app n =
      (α_ (pointedLevel X n) (pointedLevel Y n) (pointedLevel Z n)).hom := by
  apply Pointed.tensor_ext₃'
  intro x y z
  exact PointedSSet.associator_hom_app_smashMk x y z

theorem pointed_leftUnitor (X : PointedSSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (PointedSSet.toSimplicialPointed.map (λ_ X).hom).app n =
      (λ_ (pointedLevel X n)).hom := by
  apply Pointed.tensor_ext
  intro o x
  cases o with
  | none => exact (PointedSSet.app_point (λ_ X).hom n)
  | some v => exact PointedSSet.leftUnitor_hom_app_smashMk x

theorem pointed_rightUnitor (X : PointedSSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (PointedSSet.toSimplicialPointed.map (ρ_ X).hom).app n =
      (ρ_ (pointedLevel X n)).hom := by
  apply Pointed.tensor_ext
  intro x o
  cases o with
  | none => exact (PointedSSet.app_point (ρ_ X).hom n)
  | some v => exact PointedSSet.rightUnitor_hom_app_smashMk x

@[no_expose] instance simplicialLinearizeLax : (simplicialLinearize (R := R)).LaxMonoidal :=
  Functor.LaxMonoidal.ofTensorHom (simplicialGenerator.app (𝟙_ _)) simplicialPair
    (fun f g ↦ by
      apply PointedSSet.tensor_ext
      intro n a b
      exact (pair_natural ((PointedSSet.toSimplicialPointed.map f).app n)
        ((PointedSSet.toSimplicialPointed.map g).app n) a b).symm)
    (fun X Y Z ↦ by
      apply PointedSSet.tensor_ext
      intro n ab c
      induction ab using PointedSSet.smashMk_induction with
      | h a b =>
          change Lmap ((PointedSSet.toSimplicialPointed.map (α_ X Y Z).hom).app n)
            (pair _ _ (pair _ _ a b) c) = pair _ _ a (pair _ _ b c)
          rw [pointed_associator]
          exact pair_assoc (pointedLevel X n) (pointedLevel Y n) (pointedLevel Z n) a b c)
    (fun X ↦ by
      apply PointedSSet.tensor_ext
      intro n o a
      rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex o with rfl | rfl
      · change 0 = Lmap _ (pair _ _ (e (pointedLevel (𝟙_ PointedSSet) n).point) a)
        rw [e_point]
        change 0 = Lmap _ 0
        exact (map_zero _).symm
      · change a = Lmap ((PointedSSet.toSimplicialPointed.map (λ_ X).hom).app n)
          (pair _ _ (e (PointedSSet.tensorUnitSimplex n)) a)
        rw [pointed_leftUnitor]
        exact (pair_left_unit (pointedLevel X n) a).symm)
    (fun X ↦ by
      apply PointedSSet.tensor_ext
      intro n a o
      rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex o with rfl | rfl
      · change 0 = Lmap _ (pair _ _ a (e (pointedLevel (𝟙_ PointedSSet) n).point))
        rw [e_point, map_zero, map_zero]
      · change a = Lmap ((PointedSSet.toSimplicialPointed.map (ρ_ X).hom).app n)
          (pair _ _ a (e (PointedSSet.tensorUnitSimplex n)))
        rw [pointed_rightUnitor]
        exact (pair_right_unit (pointedLevel X n) a).symm)

@[no_expose] instance simplicialLinearizeLaxBraided : (simplicialLinearize (R := R)).LaxBraided where
  braided X Y := by
    apply PointedSSet.tensor_ext
    intro n a b
    exact pair_braid (pointedLevel X n) (pointedLevel Y n) a b

instance simplicialGeneratorMonoidal : (simplicialGenerator (R := R)).IsMonoidal where
  unit := by ext n x; rfl
  tensor X Y := by
    apply PointedSSet.tensor_ext
    intro n x y
    exact (pair_e (pointedLevel X n) (pointedLevel Y n) x y).symm

end StableAdams.EilenbergMacLaneRingSpectrum
