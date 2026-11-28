module

public import StableAdams.Algebra.Category.ModuleCat.ReducedFree.SmashPairing
import all ImportGraph.Shake.Algebra
import all Mathlib.Analysis.InnerProductSpace.Reproducing.Operations
import all Mathlib.CategoryTheory.Bicategory.Span.Basic
import all Mathlib.FieldTheory.RatFunc.Luroth
import all Mathlib.Topology.UniformSpace.ProdApproximation
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import all TauCeti.Topology.PathSpace.Moore
import StableAdams.AlgebraicTopology.Completion.AffineResolution.ReducedFreeProduct
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory

universe u
noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.ArithmeticFractureSquare.ReducedFree

variable {R : Type u} [CommRing R]

theorem pair_assoc (X Y Z : Pointed.{u}) (a : Lmod R X) (b : Lmod R Y)
    (c : Lmod R Z) :
    Lmap (α_ X Y Z).hom (pair (X ⊗ Y) Z (pair X Y a b) c) =
      pair X (Y ⊗ Z) a (pair Y Z b c) := by
  have h :
      (pair X Y).compr₂ ((Lmap (α_ X Y Z).hom).comp ((pair (X ⊗ Y) Z).flip c)) =
        (pair X (Y ⊗ Z)).compl₂ ((pair Y Z).flip c) := by
    apply Lmod_ext
    intro x
    apply Lmod_ext
    intro y
    change Lmap (α_ X Y Z).hom (pair (X ⊗ Y) Z (pair X Y (e x) (e y)) c) =
      pair X (Y ⊗ Z) (e x) (pair Y Z (e y) c)
    rw [pair_e]
    have h' : (Lmap (R := R) (α_ X Y Z).hom).comp
        (pair (X ⊗ Y) Z (e (Pointed.smash.mk x y))) =
        (pair X (Y ⊗ Z) (e x)).comp (pair Y Z (e y)) := by
      apply Lmod_ext
      intro z
      simp only [LinearMap.comp_apply, pair_e, Lmap_e, Pointed.associator_hom_mk]
    exact LinearMap.congr_fun h' c
  exact congrArg (fun z ↦ z a b) h

theorem pair_braid (X Y : Pointed.{u}) (a : Lmod R X) (b : Lmod R Y) :
    Lmap (β_ X Y).hom (pair X Y a b) = pair Y X b a := by
  have h : (pair (R := R) X Y).compr₂ (Lmap (β_ X Y).hom) = (pair Y X).flip := by
    apply Lmod_ext
    intro x
    apply Lmod_ext
    intro y
    simp only [LinearMap.compr₂_apply, LinearMap.flip_apply, pair_e, Lmap_e,
      Pointed.braiding_hom_mk]
  exact congrArg (fun z ↦ z a b) h

def generatorUnit : 𝟙_ Pointed.{u} ⟶ (linearize (R := R)).obj (𝟙_ Pointed.{u}) :=
  ⟨fun x ↦ e x, e_point _⟩

theorem pair_left_unit (X : Pointed.{u}) (a : Lmod R X) :
    Lmap (λ_ X).hom
      (pair (𝟙_ Pointed) X (e (some PUnit.unit)) a) = a := by
  have h : (Lmap (λ_ X).hom).comp
      (pair (R := R) (𝟙_ Pointed) X (e (some PUnit.unit))) = LinearMap.id := by
    apply Lmod_ext
    intro x
    simp only [LinearMap.comp_apply, pair_e, Lmap_e, Pointed.leftUnitor_hom_mk,
      Option.elim_some, LinearMap.id_apply]
  exact LinearMap.congr_fun h a

theorem pair_right_unit (X : Pointed.{u}) (a : Lmod R X) :
    Lmap (ρ_ X).hom
      (pair X (𝟙_ Pointed) a (e (some PUnit.unit))) = a := by
  have h : (Lmap (ρ_ X).hom).comp
      ((pair (R := R) X (𝟙_ Pointed)).flip (e (some PUnit.unit))) = LinearMap.id := by
    apply Lmod_ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, pair_e, Lmap_e,
      Pointed.rightUnitor_hom_mk, Option.elim_some, LinearMap.id_apply]
  exact LinearMap.congr_fun h a

@[no_expose] instance linearizeLax : (linearize (R := R)).LaxMonoidal :=
  Functor.LaxMonoidal.ofTensorHom generatorUnit pairMap
    (fun f g ↦ pairMap_natural f g)
    (fun X Y Z ↦ by
      apply Pointed.tensor_ext₃'
      intro a b c
      exact pair_assoc X Y Z a b c)
    (fun X ↦ by
      apply Pointed.tensor_ext
      intro o a
      cases o with
      | none =>
        change 0 = Lmap (λ_ X).hom (pair (𝟙_ Pointed) X (e (𝟙_ Pointed).point) a)
        rw [e_point]
        change 0 = Lmap (λ_ X).hom 0
        exact (map_zero _).symm
      | some v => exact (pair_left_unit X a).symm)
    (fun X ↦ by
      apply Pointed.tensor_ext
      intro a o
      cases o with
      | none =>
        change 0 = Lmap (ρ_ X).hom (pair X (𝟙_ Pointed) a (e (𝟙_ Pointed).point))
        rw [e_point, map_zero, map_zero]
      | some v => exact (pair_right_unit X a).symm)

@[no_expose] instance linearizeLaxBraided : (linearize (R := R)).LaxBraided where
  braided X Y := by
    apply Pointed.tensor_ext
    intro a b
    exact pair_braid X Y a b

def generator : 𝟭 Pointed.{u} ⟶ linearize (R := R) where
  app X := ⟨fun x ↦ e x, e_point X⟩
  naturality X Y f := Pointed.Hom.ext (funext fun x ↦ (Lmap_e f x).symm)

instance generatorMonoidal : (generator (R := R)).IsMonoidal where
  unit := rfl
  tensor X Y := by
    apply Pointed.tensor_ext
    intro x y
    exact (pair_e X Y x y).symm

end StableAdams.EilenbergMacLaneRingSpectrum
