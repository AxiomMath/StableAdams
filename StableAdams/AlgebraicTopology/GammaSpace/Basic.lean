module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Degreewise
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Γ-spaces, special Γ-spaces, simplicial spectra and Segal's functor `∇`

* `GammaSpace`: functors `B : FinPt ⥤ PtSSet` from the skeleton of finite pointed sets to
  pointed simplicial sets with `B(𝟎)` the point.
* `segalMap`, `IsSpecial`: the map `B(𝐧) → B(𝟏)ⁿ` and the condition that it is a weak
  equivalence for every `n`.
* `Spectrum`: sequences of pointed simplicial sets with structure maps `Σ ∧ Eₙ → Eₙ₊₁`.
* `nabla`: Segal's spectrification functor, `∇(B)ₙ = diag B(Sⁿ)`, with structure maps induced by
  `{x} × Sⁿₖ → Sⁿ⁺¹ₖ`.
-/

open CategoryTheory Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

/-! ### Diagonals of bisimplicial objects -/

section Diagonal

variable {C : Type*} [Category C]

/-- The diagonal `K ↦ (F K)_K` of a bisimplicial object `F : Δᵒᵖ ⥤ Δᵒᵖ ⥤ C`. -/
@[simps]
def diagonal (F : SimplexCategoryᵒᵖ ⥤ SimplicialObject C) : SimplicialObject C where
  obj K := (F.obj K).obj K
  map {K L} θ := (F.map θ).app K ≫ (F.obj L).map θ
  map_id K := by simp
  map_comp {K L M} f g := by
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    congr 1
    rw [← Category.assoc, ← Category.assoc, (F.map g).naturality f]

/-- Functoriality of the diagonal. -/
@[simps]
def diagonalMap {F G : SimplexCategoryᵒᵖ ⥤ SimplicialObject C} (φ : F ⟶ G) :
    diagonal F ⟶ diagonal G where
  app K := (φ.app K).app K
  naturality {K L} θ := by
    change ((F.map θ).app K ≫ (F.obj L).map θ) ≫ (φ.app L).app L =
      (φ.app K).app K ≫ ((G.map θ).app K ≫ (G.obj L).map θ)
    rw [Category.assoc, (φ.app L).naturality θ, ← Category.assoc, ← Category.assoc]
    congr 1
    have := NatTrans.congr_app (φ.naturality θ) K
    simpa only [NatTrans.comp_app] using this

end Diagonal

/-! ### Γ-spaces -/

/-- A diagram `FinPt ⥤ PtSSet` is reduced when its value on `𝟎` is the point. -/
def IsReduced : ObjectProperty (FinPt ⥤ PtSSet.{u}) :=
  fun B => ∀ K, Subsingleton ((B.obj (FinPt.of 0)).obj K)

/-- The category of Γ-spaces: reduced functors from finite pointed sets to pointed simplicial
sets, with natural transformations. -/
abbrev GammaSpace := (IsReduced.{u}).FullSubcategory

namespace GammaSpace

variable (B : GammaSpace.{u})

/-- Applying a based map of finite sets, at simplicial level `K`, to a simplex. -/
abbrev act {X Y : FinPt} (f : X ⟶ Y) (K : SimplexCategoryᵒᵖ) :
    (B.obj.obj X).obj K → (B.obj.obj Y).obj K :=
  ((B.obj.map f).app K).toFun

lemma act_comp {X Y Z : FinPt} (f : X ⟶ Y) (g : Y ⟶ Z) (K : SimplexCategoryᵒᵖ)
    (b : (B.obj.obj X).obj K) : B.act (f ≫ g) K b = B.act g K (B.act f K b) := by
  simp only [act, Functor.map_comp, NatTrans.comp_app, Pointed.Hom.comp_toFun',
    Function.comp_apply]

lemma act_id {X : FinPt} (K : SimplexCategoryᵒᵖ) (b : (B.obj.obj X).obj K) :
    B.act (𝟙 X) K b = b := by
  simp only [act, CategoryTheory.Functor.map_id, NatTrans.id_app, Pointed.Hom.id_toFun', id]

lemma act_point {X Y : FinPt} (f : X ⟶ Y) (K : SimplexCategoryᵒᵖ) :
    B.act f K (B.obj.obj X |>.obj K).point = ((B.obj.obj Y).obj K).point :=
  ((B.obj.map f).app K).map_point

lemma act_naturality {X Y : FinPt} (f : X ⟶ Y) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L)
    (b : (B.obj.obj X).obj K) :
    B.act f L (((B.obj.obj X).map θ).toFun b) = ((B.obj.obj Y).map θ).toFun (B.act f K b) := by
  exact congrFun (congrArg Pointed.Hom.toFun ((B.obj.map f).naturality θ)) b

/-- A Γ-space sends the zero map to the constant map at the basepoint. -/
lemma act_zeroHom (X Y : FinPt) (K : SimplexCategoryᵒᵖ) (b : (B.obj.obj X).obj K) :
    B.act (FinPt.zeroHom X Y) K b = ((B.obj.obj Y).obj K).point := by
  rw [FinPt.zeroHom_eq, act_comp]
  have := B.property K
  rw [Subsingleton.elim (B.act (FinPt.toZero X) K b) ((B.obj.obj (FinPt.of 0)).obj K).point]
  exact B.act_point _ K

/-! ### The Segal condition -/

/-- The Segal map `B(𝐧) → B(𝟏)ⁿ`, `x ↦ (B(pᵢ) x)ᵢ`, of underlying simplicial sets. -/
def segalMap (n : ℕ) :
    PtSSet.toSSet.obj (B.obj.obj (FinPt.of n)) ⟶
      SSetPow (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) n where
  app K := TypeCat.ofHom fun x i => B.act (FinPt.proj n i) K x
  naturality K L θ := by
    ext x
    funext i
    exact B.act_naturality (FinPt.proj n i) θ x

@[simp] lemma segalMap_app (n : ℕ) (K : SimplexCategoryᵒᵖ) (x : (B.obj.obj (FinPt.of n)).obj K)
    (i : Fin n) : (B.segalMap n).app K x i = B.act (FinPt.proj n i) K x := rfl

/-- A Γ-space is special when every Segal map is a weak equivalence. -/
def IsSpecial : Prop := ∀ n : ℕ, SSetW.IsWeakEquivalence (B.segalMap n)

/-- The full subcategory of special Γ-spaces. -/
def specialProperty : ObjectProperty GammaSpace.{u} := fun B => B.IsSpecial

end GammaSpace

/-! ### Simplicial spectra -/

/-- A simplicial spectrum: pointed simplicial sets `Eₙ` with structure maps `Σ ∧ Eₙ → Eₙ₊₁`. -/
structure Spectrum where
  /-- the levels -/
  E : ℕ → PtSSet.{u}
  /-- the structure maps -/
  σ : ∀ n, PtSSet.smash ptCircle (E n) ⟶ E (n + 1)

namespace Spectrum

/-- Maps of spectra: levelwise maps commuting with the structure maps. -/
@[ext]
structure Hom (X Y : Spectrum.{u}) where
  /-- the levelwise maps -/
  f : ∀ n, X.E n ⟶ Y.E n
  comm : ∀ n, X.σ n ≫ f (n + 1) = PtSSet.smashMap (𝟙 _) (f n) ≫ Y.σ n

instance : Category Spectrum.{u} where
  Hom := Hom
  id X := ⟨fun n => 𝟙 _, fun n => by
    simp only [Category.comp_id]
    rw [show PtSSet.smashMap (𝟙 ptCircle) (𝟙 (X.E n)) = 𝟙 _ from ?_, Category.id_comp]
    exact NatTrans.ext <| funext fun K => PointedSmash.hom_ext fun _ _ => rfl⟩
  comp {X Y Z} a b := ⟨fun n => a.f n ≫ b.f n, fun n => by
    rw [← Category.assoc, a.comm, Category.assoc, b.comm, ← Category.assoc]
    congr 1
    exact NatTrans.ext <| funext fun K => PointedSmash.hom_ext fun _ _ => rfl⟩

@[simp] lemma id_f (X : Spectrum.{u}) (n : ℕ) : (𝟙 X : Hom X X).f n = 𝟙 _ := rfl

@[simp] lemma comp_f {X Y Z : Spectrum.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (n : ℕ) :
    (a ≫ b : Hom X Z).f n = a.f n ≫ b.f n := rfl

@[ext] lemma hom_ext {X Y : Spectrum.{u}} {a b : X ⟶ Y} (h : ∀ n, a.f n = b.f n) : a = b :=
  Hom.ext (funext h)

end Spectrum

/-! ### Segal's spectrification functor `∇` -/

namespace GammaSpace

variable (B : GammaSpace.{u})

/-- The bisimplicial pointed set `(k, l) ↦ B(Sⁿₖ)ₗ`. -/
def onSphere (n : ℕ) : SimplexCategoryᵒᵖ ⥤ PtSSet.{u} := sphere n ⋙ B.obj

/-- The `n`-th level `∇(B)ₙ = B(Sⁿ)`, the diagonal of `(k, l) ↦ B(Sⁿₖ)ₗ`. -/
def nablaLevel (n : ℕ) : PtSSet.{u} := diagonal (B.onSphere n)

/-- The structure map at simplicial level `K`: `x ∧ b ↦ B(s ↦ x ∧ s)(b)`. -/
def nablaStructApp (n : ℕ) (K : SimplexCategoryᵒᵖ) :
    (PtSSet.smash ptCircle (B.nablaLevel n)).obj K ⟶ (B.nablaLevel (n + 1)).obj K :=
  PointedSmash.lift
    (fun x b => B.act (FinPt.smashLeft (circle.obj K) x.down ((sphere n).obj K)) K b)
    (fun b => by
      change B.act (FinPt.smashLeft (circle.obj K) 0 ((sphere n).obj K)) K b = _
      rw [FinPt.smashLeft_zero]
      exact B.act_zeroHom _ _ K b)
    (fun x => B.act_point _ K)

lemma nablaStruct_aux (n : ℕ) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (x : (circle.obj K).Elt)
    (b : (B.obj.obj ((sphere n).obj K)).obj K) :
    B.act (FinPt.smashLeft (circle.obj L) ((circle.map θ).toFun x) ((sphere n).obj L)) K
        (B.act ((sphere n).map θ) K b) =
      B.act ((sphere (n + 1)).map θ) K
        (B.act (FinPt.smashLeft (circle.obj K) x ((sphere n).obj K)) K b) := by
  rw [← act_comp]
  calc _ = B.act (FinPt.smashLeft (circle.obj K) x ((sphere n).obj K) ≫
        FinPt.smashHom (circle.map θ) ((sphere n).map θ)) K b := by
          rw [FinPt.smashLeft_naturality]
    _ = _ := B.act_comp _ _ K b

/-- The structure map `Σ ∧ ∇(B)ₙ → ∇(B)ₙ₊₁`. -/
def nablaStruct (n : ℕ) : PtSSet.smash ptCircle (B.nablaLevel n) ⟶ B.nablaLevel (n + 1) where
  app K := B.nablaStructApp n K
  naturality K L θ := PointedSmash.hom_ext fun x b => by
    change B.act (FinPt.smashLeft (circle.obj L) (circle.map θ |>.toFun x.down)
        ((sphere n).obj L)) L (((B.obj.obj ((sphere n).obj L)).map θ).toFun
          (B.act ((sphere n).map θ) K b)) =
      ((B.obj.obj ((sphere (n + 1)).obj L)).map θ).toFun
        (B.act ((sphere (n + 1)).map θ) K
          (B.act (FinPt.smashLeft (circle.obj K) x.down ((sphere n).obj K)) K b))
    rw [B.act_naturality]
    exact congrArg _ (B.nablaStruct_aux n θ x.down b)

/-- Segal's spectrum `∇(B)`. -/
def nabla : Spectrum.{u} where
  E := B.nablaLevel
  σ := B.nablaStruct

variable {B} {B' : GammaSpace.{u}}

/-- The levelwise map `∇(φ)ₙ`. -/
def nablaLevelMap (φ : B ⟶ B') (n : ℕ) : B.nablaLevel n ⟶ B'.nablaLevel n :=
  diagonalMap (Functor.whiskerLeft (sphere n) φ.hom)

lemma nablaLevelMap_app_toFun (φ : B ⟶ B') (n : ℕ) (K : SimplexCategoryᵒᵖ)
    (b : (B.nablaLevel n).obj K) :
    ((nablaLevelMap φ n).app K).toFun b = ((φ.hom.app ((sphere n).obj K)).app K).toFun b := rfl

/-- `∇` on morphisms. -/
def nablaMap (φ : B ⟶ B') : B.nabla ⟶ B'.nabla :=
  ⟨nablaLevelMap φ, fun n => by
    refine NatTrans.ext <| funext fun K => PointedSmash.hom_ext fun x b => ?_
    have := congrFun (congrArg Pointed.Hom.toFun (congrArg (fun t => NatTrans.app t K)
      (φ.hom.naturality (FinPt.smashLeft (circle.obj K) x.down ((sphere n).obj K))))) b
    exact this⟩

end GammaSpace

/-- Segal's spectrification functor `∇ : Γ-spaces ⥤ spectra`. -/
@[simps]
def nablaFunctor : GammaSpace.{u} ⥤ Spectrum.{u} where
  obj B := B.nabla
  map φ := GammaSpace.nablaMap φ
  map_id B := Spectrum.hom_ext fun n => rfl
  map_comp φ ψ := Spectrum.hom_ext fun n => rfl

end StableAdams.GammaSpaceHomotopyTheory
