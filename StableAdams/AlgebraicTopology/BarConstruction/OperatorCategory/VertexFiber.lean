module

public import StableAdams.AlgebraicTopology.BarConstruction.OperatorCategory.TotalBar
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The total operator bar: the vertex-fibre inclusion and maps of modules

* `ιF X b : X(b) → T_D X`, the constant string at `b` with identity operators: the strict vertex
  fibre inclusion.
* `DModHom X Y`: a map of `D`-modules, simplicial maps commuting with every action.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.SectionedFibrationClassification.OpRec

variable {B : Type u} [Category.{u} B] {D : DegCat B} (X : DMod D)

/-- An element of `X(b)` in degree `q`, as an object of `El X q`. -/
def elMk {q : ℕ} (b : B) (x : (X.X b).obj (op ⦋q⦌)) : El X q := (Xq X q).elementsMk b x

lemma tbar_map_apply {U U' : SimplexCategoryᵒᵖ} (θ : U ⟶ U') (σ : (TBar X).obj U) :
    (TBar X).map θ σ = (SimplexCategory.toCat.map θ.unop).toFunctor ⋙
      ((σ : ComposableArrows (El X U.unop.len) U.unop.len) ⋙ elMap X θ.unop) := rfl

lemma ιF_nat_pt (b : B) {U U' : SimplexCategoryᵒᵖ} (θ : U ⟶ U') (x : (X.X b).obj U) :
    ((Functor.const (Fin (U'.unop.len + 1))).obj
      (elMk X (q := U'.unop.len) b ((X.X b).map θ x)) : (TBar X).obj U') =
    (TBar X).map θ ((Functor.const (Fin (U.unop.len + 1))).obj
      (elMk X (q := U.unop.len) b x) : (TBar X).obj U) := by
  refine Eq.trans ?_ (tbar_map_apply X θ _).symm
  refine ComposableArrows.ext (fun i => rfl) fun i hi => ?_
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  simp only [ComposableArrows.map', Functor.const_obj_map]
  change 𝟙 _ = (elMap X θ.unop).map (𝟙 (elMk X (q := U.unop.len) b x))
  exact ((elMap X θ.unop).map_id _).symm

/-- **The vertex-fibre inclusion** `X(b) → T_D X`: constant strings with identity operators. -/
def ιF (b : B) : X.X b ⟶ TBar X where
  app U := TypeCat.ofHom fun x =>
    ((Functor.const (Fin (U.unop.len + 1))).obj (elMk X (q := U.unop.len) b x) : (TBar X).obj U)
  naturality {U U'} θ := by
    ext x
    exact ιF_nat_pt X b θ x

variable {X}

variable (X)

/-! ### Functoriality in maps of modules -/

/-- A map of `D`-modules: simplicial maps commuting with every action. -/
structure DModHom (X Y : DMod D) where
  /-- the components -/
  φ : ∀ a : B, X.X a ⟶ Y.X a
  comm : ∀ {q : ℕ} {a b : B} (f : D.H q a b) (x : (X.X a).obj (op ⦋q⦌)),
    (φ b).app _ (X.act f x) = Y.act f ((φ a).app _ x)

variable {X} {Y : DMod D} (φ : DModHom X Y)

end StableAdams.SectionedFibrationClassification.OpRec
