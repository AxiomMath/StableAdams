module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Degreewise
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The symmetric monoidal structure given by the smash product

Pointed types form a symmetric monoidal category under the smash product `X ∧ Y`, with unit
`S⁰ = {*, 1}`; associativity and symmetry are the canonical coordinate identifications.
Pointed simplicial sets inherit the degreewise structure, whose tensor product is exactly the
degreewise smash `PtSSet.smash`.

The instances are scoped to `StableAdams.GammaSpaceHomotopyTheory.Smash`, since pointed types also carry the cartesian
monoidal structure.
-/

open CategoryTheory MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace PointedSmash

variable {W X Y Z X' Y' Z' : Pointed.{u}}

lemma hom_ext_left {f g : obj (obj X Y) Z ⟶ W}
    (h : ∀ x y z, f.toFun (mk (mk x y) z) = g.toFun (mk (mk x y) z)) : f = g :=
  hom_ext fun q z => by
    obtain ⟨x, y, rfl⟩ := mk_surjective q
    exact h x y z

lemma hom_ext_right {f g : obj X (obj Y Z) ⟶ W}
    (h : ∀ x y z, f.toFun (mk x (mk y z)) = g.toFun (mk x (mk y z))) : f = g :=
  hom_ext fun x q => by
    obtain ⟨y, z, rfl⟩ := mk_surjective q
    exact h x y z

/-- The associator `(X ∧ Y) ∧ Z → X ∧ (Y ∧ Z)`. -/
def assocHom (X Y Z : Pointed.{u}) : obj (obj X Y) Z ⟶ obj X (obj Y Z) :=
  lift (fun q z => (lift (fun x y => mk x (mk y z)) (fun y => by simp) (fun x => by simp)).toFun q)
    (fun z => by
      exact mk_point_left _) (fun q => by
      obtain ⟨x, y, rfl⟩ := mk_surjective q
      simp)

/-- The inverse associator `X ∧ (Y ∧ Z) → (X ∧ Y) ∧ Z`. -/
def assocInv (X Y Z : Pointed.{u}) : obj X (obj Y Z) ⟶ obj (obj X Y) Z :=
  lift (fun x q => (lift (fun y z => mk (mk x y) z) (fun y => by simp) (fun x => by simp)).toFun q)
    (fun q => by
      obtain ⟨y, z, rfl⟩ := mk_surjective q
      simp) (fun x => by
      exact mk_point_right _)

@[simp] lemma assocHom_mk (x : X) (y : Y) (z : Z) :
    (assocHom X Y Z).toFun (mk (mk x y) z) = mk x (mk y z) := rfl

@[simp] lemma assocInv_mk (x : X) (y : Y) (z : Z) :
    (assocInv X Y Z).toFun (mk x (mk y z)) = mk (mk x y) z := rfl

/-- The associator isomorphism. -/
def assoc (X Y Z : Pointed.{u}) : obj (obj X Y) Z ≅ obj X (obj Y Z) where
  hom := assocHom X Y Z
  inv := assocInv X Y Z
  hom_inv_id := hom_ext_left fun _ _ _ => rfl
  inv_hom_id := hom_ext_right fun _ _ _ => rfl

/-- The unit `S⁰ = {*, 1}`. -/
abbrev unit : Pointed.{u} := ⟨ULift.{u} Bool, ⟨false⟩⟩

/-- The left unitor `S⁰ ∧ X ≅ X`. -/
def leftUnitor (X : Pointed.{u}) : obj unit X ≅ X where
  hom := lift (fun b x => if b.down then x else X.point) (fun _ => rfl) (fun b => by simp)
  inv := ⟨fun x => mk (⟨true⟩ : unit.{u}.X) x, by simp⟩
  hom_inv_id := hom_ext fun b x => by
    obtain ⟨b⟩ := b
    cases b
    · change mk (X := unit.{u}) ⟨true⟩ X.point = mk (X := unit.{u}) ⟨false⟩ x
      rw [mk_point_right]
      exact (mk_point_left (X := unit) x).symm
    · rfl
  inv_hom_id := Pointed.Hom.ext rfl

/-- The right unitor `X ∧ S⁰ ≅ X`. -/
def rightUnitor (X : Pointed.{u}) : obj X unit ≅ X where
  hom := lift (fun x b => if b.down then x else X.point) (fun b => by simp) (fun _ => rfl)
  inv := ⟨fun x => mk x (⟨true⟩ : unit.{u}.X), by simp⟩
  hom_inv_id := hom_ext fun x b => by
    obtain ⟨b⟩ := b
    cases b
    · change mk (Y := unit.{u}) X.point ⟨true⟩ = mk (Y := unit.{u}) x ⟨false⟩
      rw [mk_point_left]
      exact (mk_point_right (Y := unit) x).symm
    · rfl
  inv_hom_id := Pointed.Hom.ext rfl

/-- The symmetry `X ∧ Y ≅ Y ∧ X`. -/
def braid (X Y : Pointed.{u}) : obj X Y ≅ obj Y X where
  hom := lift (fun x y => mk y x) (fun _ => by simp) (fun _ => by simp)
  inv := lift (fun y x => mk x y) (fun _ => by simp) (fun _ => by simp)
  hom_inv_id := hom_ext fun _ _ => rfl
  inv_hom_id := hom_ext fun _ _ => rfl

end PointedSmash

namespace Smash

open PointedSmash

/-- The monoidal data of the smash product on pointed types. -/
@[implicit_reducible]
def monoidalStruct : MonoidalCategoryStruct Pointed.{u} where
  tensorObj := obj
  whiskerLeft X _ _ g := map (𝟙 X) g
  whiskerRight f Y := map f (𝟙 Y)
  tensorHom f g := map f g
  tensorUnit := unit
  associator := assoc
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

attribute [local instance] monoidalStruct

/-- The smash product makes pointed types a monoidal category. -/
@[implicit_reducible]
def monoidal : MonoidalCategory Pointed.{u} :=
  .ofTensorHom
    (id_tensorHom_id := fun _ _ => hom_ext fun _ _ => rfl)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => hom_ext fun _ _ => rfl)
    (associator_naturality := fun _ _ _ => hom_ext_left fun _ _ _ => rfl)
    (leftUnitor_naturality := fun f => hom_ext fun b x => by
      obtain ⟨b⟩ := b
      cases b
      · exact f.map_point.symm
      · rfl)
    (rightUnitor_naturality := fun f => hom_ext fun x b => by
      obtain ⟨b⟩ := b
      cases b
      · exact f.map_point.symm
      · rfl)
    (pentagon := fun W X Y Z => hom_ext_left fun q y z => by
      obtain ⟨w, x, rfl⟩ := mk_surjective q
      rfl)
    (triangle := fun X Y => hom_ext_left fun x b y => by
      obtain ⟨b⟩ := b
      cases b
      · change mk x Y.point = mk X.point y
        rw [mk_point_right, mk_point_left]
      · rfl)

attribute [local instance] monoidal

/-- The smash product is symmetric. -/
@[implicit_reducible]
def symmetric : SymmetricCategory Pointed.{u} where
  braiding := braid
  braiding_naturality_right _ _ _ _ := hom_ext fun _ _ => rfl
  braiding_naturality_left _ _ := hom_ext fun _ _ => rfl
  hexagon_forward _ _ _ := hom_ext_left fun _ _ _ => rfl
  hexagon_reverse _ _ _ := hom_ext_right fun _ _ _ => rfl
  symmetry _ _ := hom_ext fun _ _ => rfl

scoped[StableAdams.GammaSpaceHomotopyTheory.Smash] attribute [instance] StableAdams.GammaSpaceHomotopyTheory.Smash.monoidal
scoped[StableAdams.GammaSpaceHomotopyTheory.Smash] attribute [instance] StableAdams.GammaSpaceHomotopyTheory.Smash.symmetric

/-- The degreewise tensor product of pointed simplicial sets is the degreewise smash. -/
lemma tensorObj_eq_smash (A B : PtSSet.{u}) : A ⊗ B = PtSSet.smash A B := rfl

end Smash

end StableAdams.GammaSpaceHomotopyTheory
