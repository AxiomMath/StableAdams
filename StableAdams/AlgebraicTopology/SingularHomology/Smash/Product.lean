module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicTopology Topology
open scoped Topology

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.SmashHomologyInputs

section Homology

variable {k : Type u} [CommRing k]

abbrev H (M : ModuleCat.{u} k) (X : TopCat.{u}) (n : ℕ) :=
  ((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj X

abbrev Hmap (M : ModuleCat.{u} k) {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :=
  ((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).map f

theorem free_of_homology_iso (M : ModuleCat.{u} k) {X Y : TopCat.{u}} (f : X ⟶ Y)
    (n : ℕ) [Module.Free k (H M X n)] [IsIso (Hmap M f n)] :
    Module.Free k (H M Y n) :=
  .of_equiv (asIso (Hmap M f n)).toLinearEquiv

theorem isIso_homologyMap_tensor {X Y X' Y' : TopCat.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (M N : ModuleCat.{u} k) [Module.Projective k M] [Module.Projective k N]
    [∀ n, Projective (H M X n)] [∀ n, Projective (H N Y n)]
    [∀ n, Projective (H M X' n)] [∀ n, Projective (H N Y' n)]
    [∀ n, IsIso (Hmap M f n)] [∀ n, IsIso (Hmap N g n)] (n : ℕ) :
    IsIso (Hmap (M ⊗ N) (f ⊗ₘ g) n) := by
  let e := GradedObject.Monoidal.tensorIso
    (GradedObject.isoMk _ _ fun p ↦ asIso (Hmap M f p))
    (GradedObject.isoMk _ _ fun q ↦ asIso (Hmap N g q))
  have : IsIso (GradedObject.Monoidal.tensorHom (fun p ↦ Hmap M f p)
      (fun q ↦ Hmap N g q) n) := (GradedObject.eval n).map_isIso e.hom
  have := TopCat.isIso_singularHomologyKunneth_of_projective_homology X Y M N n
  have := TopCat.isIso_singularHomologyKunneth_of_projective_homology X' Y' M N n
  rw [← isIso_comp_left_iff (TopCat.singularHomologyKunneth X Y M N n),
    ← TopCat.singularHomologyKunneth_naturality f g M N n]
  infer_instance

theorem isIso_homologyMap_prod {X Y X' Y' : TopCat.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    [∀ n, Projective (H (𝟙_ (ModuleCat.{u} k)) X n)]
    [∀ n, Projective (H (𝟙_ (ModuleCat.{u} k)) Y n)]
    [∀ n, Projective (H (𝟙_ (ModuleCat.{u} k)) X' n)]
    [∀ n, Projective (H (𝟙_ (ModuleCat.{u} k)) Y' n)]
    [∀ n, IsIso (Hmap (𝟙_ (ModuleCat.{u} k)) f n)]
    [∀ n, IsIso (Hmap (𝟙_ (ModuleCat.{u} k)) g n)] (n : ℕ) :
    IsIso (Hmap (𝟙_ (ModuleCat.{u} k)) (f ⊗ₘ g) n) := by
  have := isIso_homologyMap_tensor f g (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)) n
  let e := (singularHomologyFunctor (ModuleCat.{u} k) n).mapIso
    (λ_ (𝟙_ (ModuleCat.{u} k)))
  have h := e.hom.naturality (f ⊗ₘ g)
  rw [← isIso_comp_left_iff (e.hom.app (X ⊗ Y)), ← h]
  infer_instance

end Homology

end StableAdams.ArithmeticFractureSquare.SmashHomologyInputs
