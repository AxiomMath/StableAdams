module

public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Circle
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Pointed simplicial sets and the smash product

Pointed simplicial sets are modeled as simplicial objects in `Pointed`. The smash product of
pointed types `X ∧ Y = (X × Y)/(X ∨ Y)` is the quotient of `X × Y` collapsing the wedge to the
basepoint; maps out of it are maps out of `X × Y` killing the wedge. The smash of pointed
simplicial sets is computed degreewise.

We also record the forgetful functor to simplicial sets, the pointed simplicial circle and
spheres induced from `StableAdams.GammaSpaceHomotopyTheory.circle`, `StableAdams.GammaSpaceHomotopyTheory.sphere`, and the Segal product.
-/

open CategoryTheory Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace PointedSmash

variable {X Y X' Y' X'' Y'' Z : Pointed.{u}}

/-- The relation identifying all points of the wedge `X ∨ Y ⊆ X × Y`. -/
def wedgeRel (X Y : Pointed.{u}) (p q : X × Y) : Prop :=
  (p.1 = X.point ∨ p.2 = Y.point) ∧ (q.1 = X.point ∨ q.2 = Y.point)

/-- The smash product `X ∧ Y` of pointed types. -/
def obj (X Y : Pointed.{u}) : Pointed.{u} :=
  ⟨Quot (wedgeRel X Y), Quot.mk _ (X.point, Y.point)⟩

/-- The class `x ∧ y`. -/
def mk (x : X) (y : Y) : obj X Y := Quot.mk _ (x, y)

lemma mk_surjective (z : obj X Y) : ∃ x y, mk x y = z := by
  induction z using Quot.inductionOn with
  | h p => exact ⟨p.1, p.2, rfl⟩

@[simp] lemma mk_point_left (y : Y) : mk X.point y = (obj X Y).point :=
  Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

@[simp] lemma mk_point_right (x : X) : mk x Y.point = (obj X Y).point :=
  Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩

/-- Pointed maps out of `X ∧ Y` from maps on `X × Y` killing the wedge. -/
def lift (f : X → Y → Z) (hl : ∀ y, f X.point y = Z.point) (hr : ∀ x, f x Y.point = Z.point) :
    obj X Y ⟶ Z :=
  ⟨Quot.lift (fun p => f p.1 p.2) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨h1, h2⟩
    have e1 : f a b = Z.point := by rcases h1 with h | h <;> simp only at h <;> simp [h, hl, hr]
    have e2 : f c d = Z.point := by rcases h2 with h | h <;> simp only at h <;> simp [h, hl, hr]
    exact e1.trans e2.symm), hl _⟩

@[simp] lemma lift_mk (f : X → Y → Z) (hl) (hr) (x : X) (y : Y) :
    (lift f hl hr).toFun (mk x y) = f x y := rfl

lemma hom_ext {f g : obj X Y ⟶ Z} (h : ∀ x y, f.toFun (mk x y) = g.toFun (mk x y)) : f = g := by
  apply Pointed.Hom.ext
  funext z
  obtain ⟨x, y, rfl⟩ := mk_surjective z
  exact h x y

/-- The smash product of pointed maps. -/
def map (f : X ⟶ X') (g : Y ⟶ Y') : obj X Y ⟶ obj X' Y' :=
  lift (fun x y => mk (f.toFun x) (g.toFun y)) (fun y => by simp [f.map_point])
    (fun x => by simp [g.map_point])

@[simp] lemma map_mk (f : X ⟶ X') (g : Y ⟶ Y') (x : X) (y : Y) :
    (map f g).toFun (mk x y) = mk (f.toFun x) (g.toFun y) := rfl

end PointedSmash

/-- Pointed simplicial sets, as simplicial objects in pointed types. -/
abbrev PtSSet := SimplicialObject Pointed.{u}

namespace PtSSet

/-- The forgetful functor from pointed types to types. -/
@[simps]
def forgetPt : Pointed.{u} ⥤ Type u where
  obj X := X
  map f := TypeCat.ofHom f.toFun

/-- The underlying simplicial set of a pointed simplicial set. -/
def toSSet : PtSSet.{u} ⥤ SSet.{u} := (Functor.whiskeringRight _ _ _).obj forgetPt

@[simp] lemma toSSet_obj_obj (X : PtSSet.{u}) (K : SimplexCategoryᵒᵖ) :
    (toSSet.obj X).obj K = X.obj K := rfl

/-- The degreewise smash product of pointed simplicial sets. -/
abbrev smash (X Y : PtSSet.{u}) : PtSSet.{u} where
  obj K := PointedSmash.obj (X.obj K) (Y.obj K)
  map θ := PointedSmash.map (X.map θ) (Y.map θ)
  map_id K := PointedSmash.hom_ext fun x y => by
    change PointedSmash.mk ((X.map (𝟙 K)).toFun x) ((Y.map (𝟙 K)).toFun y) = PointedSmash.mk x y
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  map_comp f g := PointedSmash.hom_ext fun x y => by
    change PointedSmash.mk ((X.map (f ≫ g)).toFun x) ((Y.map (f ≫ g)).toFun y) =
      PointedSmash.mk ((X.map g).toFun ((X.map f).toFun x)) ((Y.map g).toFun ((Y.map f).toFun y))
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rfl

lemma smash_obj (X Y : PtSSet.{u}) (K : SimplexCategoryᵒᵖ) :
    (smash X Y).obj K = PointedSmash.obj (X.obj K) (Y.obj K) := rfl

lemma smash_map (X Y : PtSSet.{u}) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) :
    (smash X Y).map θ = PointedSmash.map (X.map θ) (Y.map θ) := rfl

/-- The smash product of maps of pointed simplicial sets. -/
def smashMap {X Y X' Y' : PtSSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') : smash X Y ⟶ smash X' Y' where
  app K := PointedSmash.map (f.app K) (g.app K)
  naturality K L θ := PointedSmash.hom_ext fun x y => by
    have h1 := congrFun (congrArg Pointed.Hom.toFun (f.naturality θ)) x
    have h2 := congrFun (congrArg Pointed.Hom.toFun (g.naturality θ)) y
    simp only [Pointed.Hom.comp_toFun', Function.comp_apply] at h1 h2
    change PointedSmash.mk ((f.app L).toFun ((X.map θ).toFun x))
        ((g.app L).toFun ((Y.map θ).toFun y)) =
      PointedSmash.mk ((X'.map θ).toFun ((f.app K).toFun x))
        ((Y'.map θ).toFun ((g.app K).toFun y))
    rw [h1, h2]

end PtSSet

namespace FinPt

/-- A finite pointed set as a pointed type (in any universe). -/
@[simps]
def toPointed : FinPt ⥤ Pointed.{u} where
  obj X := ⟨ULift.{u} X.Elt, ⟨0⟩⟩
  map f := ⟨fun x => ⟨f.toFun x.down⟩, by simp⟩

end FinPt

/-- The pointed simplicial circle `Σ = Δ[1]/∂Δ[1]`. -/
def ptCircle : PtSSet.{u} := circle ⋙ FinPt.toPointed

/-- The pointed simplicial sphere `Sⁿ`. -/
def ptSphere (n : ℕ) : PtSSet.{u} := sphere n ⋙ FinPt.toPointed

/-- The degreewise product `Xⁿ` of a simplicial set, the target of the Segal map. -/
@[simps]
def SSetPow (X : SSet.{u}) (n : ℕ) : SSet.{u} where
  obj K := Fin n → X.obj K
  map θ := TypeCat.ofHom fun x i => X.map θ (x i)
  map_id K := by ext; simp
  map_comp f g := by ext; simp

end StableAdams.GammaSpaceHomotopyTheory
