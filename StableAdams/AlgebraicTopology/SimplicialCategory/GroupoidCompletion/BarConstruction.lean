module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Degreewise
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The bar constructions `N C` and `N(C ↓ y)` of a simplicial category

For a simplicial category `C` (`Category.{u}`, `SSet.{u}`-enriched) with degreewise categories
`C_q = Deg C q`:

* `nerveB C`: the bisimplicial set whose OUTER index is the nerve degree `k` and whose inner index
  is the simplicial degree `q`: `(k, q) ↦ N_k(C_q)`;
* `overB C y`: `(k, q) ↦ N_k(C_q ↓ y)`, the nerve of the over categories;
* `projB C y : overB C y ⟶ nerveB C`, induced by the forgetful functors.

They are the `Functor.flip` of the inner-first functors `q ↦ N(C_q)`, `q ↦ N(C_q ↓ y)`, so that
each inner slice is literally the nerve of a category. The degree operators act by `opF θ`
(resp. `Over.post (opF θ)`), which are strictly functorial (`post_opF_id`, `post_opF_comp`).
-/

open CategoryTheory Simplicial Opposite Limits

universe u

noncomputable section

set_option linter.deprecated false

namespace StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

section Ops

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]

lemma opF_id_map {q : ℕ} {X Y : Deg C q} (f : X ⟶ Y) :
    (opF (𝟙 (SimplexCategory.mk q))).map f = f := by
  rw [opF_map]; exact Functor.map_id_apply _ _ _

lemma opF_comp_map {p q r : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (θ' : SimplexCategory.mk q ⟶ SimplexCategory.mk r) {X Y : Deg C r} (f : X ⟶ Y) :
    (opF (θ ≫ θ')).map f = (opF θ).map ((opF θ').map f) := by
  rw [opF_map, opF_map, opF_map, op_comp]; exact Functor.map_comp_apply _ _ _ _

lemma post_opF_id (q : ℕ) (y : C) :
    (Over.post (X := toDeg q y) (opF (𝟙 (SimplexCategory.mk q))) :
      Over (toDeg q y) ⥤ Over (toDeg q y)) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun X => ?_) (fun X Y f => ?_)
  · obtain ⟨l, ⟨⟨⟩⟩, h⟩ := X
    change Over.mk ((opF (𝟙 (SimplexCategory.mk q))).map h) = _
    rw [opF_id_map]
    rfl
  · ext
    rw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
    change (opF (𝟙 (SimplexCategory.mk q))).map f.left = 𝟙 _ ≫ f.left ≫ 𝟙 _
    rw [opF_id_map, Category.id_comp, Category.comp_id]

lemma post_opF_comp {p q r : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (θ' : SimplexCategory.mk q ⟶ SimplexCategory.mk r) (y : C) :
    (Over.post (X := toDeg r y) (opF (θ ≫ θ')) : Over (toDeg r y) ⥤ Over (toDeg p y)) =
      Over.post (X := toDeg r y) (opF θ') ⋙ Over.post (X := toDeg q y) (opF θ) := by
  refine CategoryTheory.Functor.ext (fun X => ?_) (fun X Y f => ?_)
  · obtain ⟨l, ⟨⟨⟩⟩, h⟩ := X
    change Over.mk ((opF (θ ≫ θ')).map h) = Over.mk ((opF θ).map ((opF θ').map h))
    rw [opF_comp_map]; rfl
  · ext
    rw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
    change (opF (θ ≫ θ')).map f.left = 𝟙 _ ≫ (opF θ).map ((opF θ').map f.left) ≫ 𝟙 _
    rw [opF_comp_map, Category.id_comp, Category.comp_id]

end Ops

variable (C : Type u) [Category.{u} C] [SimplicialCategory C]

/-- `q ↦ N(C_q)`. -/
def nerveI : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj q := nerve (Deg C q.unop.len)
  map θ := nerveMap (opF θ.unop)
  map_id q := by
    change nerveMap (opF (𝟙 (SimplexCategory.mk q.unop.len))) = _
    rw [opF_id]; rfl
  map_comp f g := by
    change nerveMap (opF (g.unop ≫ f.unop)) = _
    rw [opF_comp]; rfl

/-- `q ↦ N(C_q ↓ y)`. -/
def overI (y : C) : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj q := nerve (Over (toDeg q.unop.len y))
  map θ := nerveMap (Over.post (X := toDeg _ y) (opF θ.unop) :
    Over (toDeg _ y) ⥤ Over (toDeg _ y))
  map_id q := by
    change nerveMap (Over.post (X := toDeg _ y) (opF (𝟙 (SimplexCategory.mk q.unop.len))) :
      Over (toDeg _ y) ⥤ Over (toDeg _ y)) = _
    rw [post_opF_id]; rfl
  map_comp f g := by
    change nerveMap (Over.post (X := toDeg _ y) (opF (g.unop ≫ f.unop)) :
      Over (toDeg _ y) ⥤ Over (toDeg _ y)) = _
    rw [post_opF_comp]; rfl

/-- The forgetful map `N(C_q ↓ y) → N(C_q)`. -/
def projI (y : C) : overI C y ⟶ nerveI C where
  app q := nerveMap (Over.forget (toDeg q.unop.len y))
  naturality _ _ _ := rfl

/-- **`(k, q) ↦ N_k(C_q)`**, outer index `k`. -/
abbrev nerveB : Bisimplicial.BisSet.{u} := (nerveI C).flip

/-- **`(k, q) ↦ N_k(C_q ↓ y)`**, outer index `k`. -/
abbrev overB (y : C) : Bisimplicial.BisSet.{u} := (overI C y).flip

/-- The projection `N(C_• ↓ y) → N(C_•)`. -/
abbrev projB (y : C) : overB C y ⟶ nerveB C := (flipFunctor _ _ _).map (projI C y)

end StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion
