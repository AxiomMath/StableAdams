module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Degreewise
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Pointed mapping objects of pointed simplicial sets

An `m`-simplex of the pointed mapping object `M(A, K)` is a family of based maps
`φₖ(α) : Aₖ → Kₖ`, indexed by `α : [k] → [m]`, natural in the sense that
`φₗ(α θ)(A(θ) a) = K(θ)(φₖ(α) a)`. Simplicial operators precompose `α`, and the basepoint is the
constant family. We prove the currying bijection
`Hom_*(A ∧ B, K) ≃ Hom_*(B, M(A, K))`, `(g_m b)_k(α)(a) = f_k [a, B(α) b]`, and define the simplicial loop object
`Ωₛ K = M(C, K)` for the simplicial circle `C`.
-/

open CategoryTheory Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace PtSSet

variable (A K : PtSSet.{u})

/-- An `m`-simplex of `M(A, K)`: a natural family of based maps `Aₖ → Kₖ` indexed by
`α : [k] → [m]`. -/
@[ext]
structure MapFam (m : SimplexCategory) : Type u where
  /-- the components -/
  app : ∀ (k : SimplexCategoryᵒᵖ), (k.unop ⟶ m) → (A.obj k ⟶ K.obj k)
  nat : ∀ {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (α : k.unop ⟶ m) (a : A.obj k),
    (app l (θ.unop ≫ α)).toFun ((A.map θ).toFun a) = (K.map θ).toFun ((app k α).toFun a)

variable {A K}

/-- The basepoint of `M(A, K)_m`: the constant family. -/
def MapFam.const (m : SimplexCategory) : MapFam A K m where
  app k _ := ⟨fun _ => (K.obj k).point, rfl⟩
  nat θ _ _ := ((K.map θ).map_point).symm

/-- Restriction of a family along `ρ : [m'] → [m]`. -/
def MapFam.restrict {m m' : SimplexCategory} (ρ : m' ⟶ m) (φ : MapFam A K m) : MapFam A K m' where
  app k α := φ.app k (α ≫ ρ)
  nat θ α a := by
    rw [Category.assoc]
    exact φ.nat θ (α ≫ ρ) a

variable (A K)

/-- The pointed mapping object `M(A, K)`. -/
abbrev mapObj : PtSSet.{u} where
  obj m := ⟨MapFam A K m.unop, MapFam.const m.unop⟩
  map ρ := ⟨MapFam.restrict ρ.unop, rfl⟩
  map_id m := by
    apply Pointed.Hom.ext; funext φ
    apply MapFam.ext; funext k α
    change φ.app k (α ≫ 𝟙 _) = φ.app k α
    rw [Category.comp_id]
  map_comp ρ ρ' := by
    apply Pointed.Hom.ext; funext φ
    apply MapFam.ext; funext k α
    change φ.app k (α ≫ ρ'.unop ≫ ρ.unop) = φ.app k ((α ≫ ρ'.unop) ≫ ρ.unop)
    rw [Category.assoc]

variable {A K} {B : PtSSet.{u}}

lemma map_comp_toFun (X : PtSSet.{u}) {k l m : SimplexCategoryᵒᵖ} (f : k ⟶ l) (g : l ⟶ m)
    (x : X.obj k) : (X.map (f ≫ g)).toFun x = (X.map g).toFun ((X.map f).toFun x) := by
  rw [CategoryTheory.Functor.map_comp]; rfl

lemma map_id_toFun (X : PtSSet.{u}) {k : SimplexCategoryᵒᵖ} (x : X.obj k) :
    (X.map (𝟙 k)).toFun x = x := by
  rw [CategoryTheory.Functor.map_id]; rfl

lemma app_naturality_toFun {X Y : PtSSet.{u}} (f : X ⟶ Y) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (x : X.obj k) : (f.app l).toFun ((X.map θ).toFun x) = (Y.map θ).toFun ((f.app k).toFun x) :=
  congrFun (congrArg Pointed.Hom.toFun (f.naturality θ)) x

/-- The curried family `(g_m b)_k(α)(a) = f_k [a, B(α) b]`. -/
def curryFam (f : smash A B ⟶ K) (m : SimplexCategoryᵒᵖ) (b : B.obj m) : MapFam A K m.unop where
  app k α := ⟨fun a => (f.app k).toFun (PointedSmash.mk a ((B.map α.op).toFun b)), by
    simp only [PointedSmash.mk_point_left]
    exact (f.app k).map_point⟩
  nat {k l} θ α a := by
    change (f.app l).toFun (PointedSmash.mk ((A.map θ).toFun a) ((B.map (α.op ≫ θ)).toFun b)) =
      (K.map θ).toFun ((f.app k).toFun (PointedSmash.mk a ((B.map α.op).toFun b)))
    rw [← app_naturality_toFun f θ, map_comp_toFun]
    rfl

/-- Currying `Hom_*(A ∧ B, K) → Hom_*(B, M(A, K))`. -/
def curry (f : smash A B ⟶ K) : B ⟶ mapObj A K where
  app m := ⟨curryFam f m, by
    apply MapFam.ext; funext k α
    apply Pointed.Hom.ext; funext a
    change (f.app k).toFun (PointedSmash.mk a ((B.map α.op).toFun (B.obj m).point)) =
      (K.obj k).point
    rw [(B.map α.op).map_point, PointedSmash.mk_point_right]
    exact (f.app k).map_point⟩
  naturality m m' ρ := by
    apply Pointed.Hom.ext; funext b
    apply MapFam.ext; funext k α
    apply Pointed.Hom.ext; funext a
    change (f.app k).toFun (PointedSmash.mk a ((B.map α.op).toFun ((B.map ρ).toFun b))) =
      (f.app k).toFun (PointedSmash.mk a ((B.map (α ≫ ρ.unop).op).toFun b))
    rw [op_comp, Quiver.Hom.op_unop, map_comp_toFun]

/-- Uncurrying `Hom_*(B, M(A, K)) → Hom_*(A ∧ B, K)`, `f_k [a, b] = (g_k b)_k(id)(a)`. -/
def uncurry (g : B ⟶ mapObj A K) : smash A B ⟶ K where
  app k := PointedSmash.lift (fun a b => (((g.app k).toFun b).app k (𝟙 _)).toFun a)
    (fun b => (((g.app k).toFun b).app k (𝟙 _)).map_point)
    (fun a => by
      rw [(g.app k).map_point]
      rfl)
  naturality {k l} θ := by
    refine PointedSmash.hom_ext fun a b => ?_
    change (((g.app l).toFun ((B.map θ).toFun b)).app l (𝟙 _)).toFun ((A.map θ).toFun a) =
      (K.map θ).toFun ((((g.app k).toFun b).app k (𝟙 _)).toFun a)
    rw [app_naturality_toFun g θ, ← ((g.app k).toFun b).nat θ (𝟙 _) a]
    change (((g.app k).toFun b).app l (𝟙 _ ≫ θ.unop)).toFun _ = _
    rw [Category.id_comp, Category.comp_id]

/-- The currying bijection `Hom_*(A ∧ B, K) ≃ Hom_*(B, M(A, K))`. -/
def curryEquiv : (smash A B ⟶ K) ≃ (B ⟶ mapObj A K) where
  toFun := curry
  invFun := uncurry
  left_inv f := by
    refine NatTrans.ext (funext fun k => PointedSmash.hom_ext fun a b => ?_)
    change (f.app k).toFun (PointedSmash.mk a ((B.map (𝟙 k.unop).op).toFun b)) =
      (f.app k).toFun (PointedSmash.mk a b)
    rw [op_id, map_id_toFun]
  right_inv g := by
    refine NatTrans.ext (funext fun m => Pointed.Hom.ext (funext fun b => ?_))
    apply MapFam.ext; funext k α
    apply Pointed.Hom.ext; funext a
    change (((g.app k).toFun ((B.map α.op).toFun b)).app k (𝟙 _)).toFun a =
      (((g.app m).toFun b).app k α).toFun a
    rw [app_naturality_toFun g α.op]
    change (((g.app m).toFun b).app k (𝟙 _ ≫ α)).toFun a = _
    rw [Category.id_comp]

@[simp] lemma curry_app_app (f : smash A B ⟶ K) (m : SimplexCategoryᵒᵖ) (b : B.obj m)
    (k : SimplexCategoryᵒᵖ) (α : k.unop ⟶ m.unop) (a : A.obj k) :
    ((((curryEquiv f).app m).toFun b).app k α).toFun a =
      (f.app k).toFun (PointedSmash.mk a ((B.map α.op).toFun b)) := rfl

/-- Postcomposition `M(A, K) → M(A, K')`. -/
def mapObjMap {K' : PtSSet.{u}} (h : K ⟶ K') : mapObj A K ⟶ mapObj A K' where
  app m := ⟨fun φ =>
    { app := fun k α => φ.app k α ≫ h.app k
      nat := fun θ α a => by
        change (h.app _).toFun ((φ.app _ _).toFun _) = _
        rw [φ.nat, app_naturality_toFun]
        rfl }, by
    apply MapFam.ext; funext k α
    apply Pointed.Hom.ext; funext a
    exact (h.app k).map_point⟩
  naturality m m' ρ := rfl

variable (A)

/-- The functor `M(A, -)`. -/
@[simps]
def mapFunctor : PtSSet.{u} ⥤ PtSSet.{u} where
  obj K := mapObj A K
  map h := mapObjMap h
  map_id K := rfl
  map_comp h h' := rfl

/-- The simplicial loop object `Ωₛ K = M(C, K)` for the simplicial circle `C`. -/
abbrev loop (K : PtSSet.{u}) : PtSSet.{u} := mapObj ptCircle K

/-- Iterated loops `Ωₛ⁰ K = K`, `Ωₛⁱ⁺¹ K = Ωₛ (Ωₛⁱ K)`. -/
def iterLoop : ℕ → PtSSet.{u} → PtSSet.{u}
  | 0, K => K
  | i + 1, K => loop (iterLoop i K)

end PtSSet

end StableAdams.GammaSpaceHomotopyTheory
