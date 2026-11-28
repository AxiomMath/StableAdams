module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.CechTypeOver
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The poset model `P(X)` of rigid covers and maps over a base

`RC(X)` is thin, so it is equivalent to its skeleton `P(X) = Skeleton RC(X)`, which has the
same universes (`Type (u+1)`, homs in `Type u`). On a thin skeletal category, naturally
isomorphic functors are equal; this turns the coherent pullback isomorphisms of the Galois
action into equalities.

We also record that maps of rigid Čech types induced by maps of simplicial rigid covers are the
maps `retOver (𝟙 X)`, so that every map in sight is "a map of rigid Čech types over a base map",
and such maps are unique.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories

instance skeleton_isThin {C : Type*} [Category C] [Quiver.IsThin C] :
    Quiver.IsThin (Skeleton C) :=
  fun _ _ => ⟨fun _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩

/-- Two functors into the skeleton of a thin category are equal as soon as, objectwise, the
representatives admit maps in both directions. -/
lemma skeleton_functor_ext {C : Type*} [Category C] [Quiver.IsThin C] {D : Type*} [Category D]
    {F₁ F₂ : D ⥤ Skeleton C}
    (h₁ : ∀ d, Nonempty ((fromSkeleton C).obj (F₁.obj d) ⟶ (fromSkeleton C).obj (F₂.obj d)))
    (h₂ : ∀ d, Nonempty ((fromSkeleton C).obj (F₂.obj d) ⟶ (fromSkeleton C).obj (F₁.obj d))) :
    F₁ = F₂ := by
  refine CategoryTheory.Functor.ext (fun e => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  let i : (fromSkeleton C).obj (F₁.obj e) ≅ (fromSkeleton C).obj (F₂.obj e) :=
    { hom := (h₁ e).some
      inv := (h₂ e).some
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
  exact skeleton_skeletal C ⟨(fromSkeleton C).preimageIso i⟩

namespace SimplicialRigidCover

variable {Ω : Type u} [Field Ω] {X : SimplicialObject Scheme.{u}}

/-- A map in `RC(X_n)` as a map over the identity. -/
lemma total_ofHom {Y : Scheme.{u}} {A B : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω Y} (h : A ⟶ B) :
    (StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.ofHom h).total = StableAdams.AlgebraicPermutativeCategories.RigidCover.totalHom h := by
  refine Sigma.hom_ext _ _ fun x => ?_
  rw [StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_HomOver_total, StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalHom]
  simp only [StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.ofHom, Category.assoc,
    StableAdams.AlgebraicPermutativeCategories.RigidCover.transport_ι]

/-- The map of rigid Čech types induced by a map of simplicial rigid covers is `retOver (𝟙 X)`. -/
lemma rigidCechType_map_eq_retOver {S S' : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X} (h : S ⟶ S') :
    (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X).map h =
      retOver (𝟙 X) S S' (fun n => (StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.ofHom (h.app n)).congr
        (by simp)) := by
  change cechDiagPi0.map (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.arrowsMap h) =
    cechDiagPi0.map (arrowsOver (𝟙 X) S S' _)
  congr 1

/-- A map of rigid Čech types is *over* `χ` when it is induced by maps of rigid covers over `χ`. -/
def IsOver {Z : SimplicialObject Scheme.{u}} (χ : Z ⟶ X) {A : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω Z}
    {S : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X}
    (m : (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω Z).obj A ⟶
      (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X).obj S) : Prop :=
  ∃ h : ∀ n : SimplexCategory, StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (χ.app (op n)) (A.cover n)
    (S.cover n), m = retOver χ A S h

lemma IsOver.eq {Z : SimplicialObject Scheme.{u}} {χ χ' : Z ⟶ X} (hχ : χ = χ')
    {A : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω Z} {S : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X}
    {m m' : (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω Z).obj A ⟶
      (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X).obj S}
    (hm : IsOver χ m) (hm' : IsOver χ' m') : m = m' := by
  obtain ⟨h, rfl⟩ := hm
  obtain ⟨h', rfl⟩ := hm'
  exact retOver_eq_of_eq hχ A S h h'

lemma IsOver.comp {Y Z : SimplicialObject Scheme.{u}} {ψ : Z ⟶ Y} {χ : Y ⟶ X}
    {A : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω Z} {B : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω Y}
    {S : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X}
    {m : (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω Z).obj A ⟶
      (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω Y).obj B}
    {m' : (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω Y).obj B ⟶
      (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X).obj S}
    (hm : IsOver ψ m) (hm' : IsOver χ m') : IsOver (ψ ≫ χ) (m ≫ m') := by
  obtain ⟨h, rfl⟩ := hm
  obtain ⟨h', rfl⟩ := hm'
  exact ⟨fun n => ((h n).comp (h' n)).congr (by simp), retOver_comp _ _ _ _ _ _ _ _⟩

lemma isOver_map {S S' : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X} (h : S ⟶ S') :
    IsOver (𝟙 X) ((StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X).map h) :=
  ⟨_, rigidCechType_map_eq_retOver h⟩

end SimplicialRigidCover

end StableAdams.EtaleHomotopyType
