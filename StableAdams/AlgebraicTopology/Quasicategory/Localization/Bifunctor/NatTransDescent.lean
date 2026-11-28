module

public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative functors with all natural transformations, and their evaluation

For relative categories `(A, W)`, `(B, V)`, `RelAll W V` is the category of relative functors
`A ⥤ B` with **all** natural transformations (not only weak ones). The evaluation of a string `x`
of `A` and a string `σ` of `RelAll W V` of the same shape is the string `evalAll x σ` of `B`, with
objects `σ_j(x_j)`; it gives the nerve of evaluation `evNAll : N A ⊗ N(RelAll) ⟶ N B`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  Opposite

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open _root_.SSet

section Generic

variable {A : Type (max u v)} [Category.{v} A] {B : Type (max u v)} [Category.{v} B]
  (W : MorphismProperty A) (V : MorphismProperty B)

/-- Relative functors. -/
abbrev RelAllP : ObjectProperty (A ⥤ B) := fun F => W ≤ V.inverseImage F

/-- **Relative functors with all natural transformations.** -/
abbrev RelAll := (RelAllP W V).FullSubcategory

variable {W V}

/-- The evaluation of a string of objects and a string of relative functors. -/
def evalAll {J : Type*} [Category J] (x : J ⥤ A) (σ : J ⥤ RelAll W V) : J ⥤ B where
  obj j := (σ.obj j).obj.obj (x.obj j)
  map {j j'} g := (σ.obj j).obj.map (x.map g) ≫ (σ.map g).hom.app (x.obj j')
  map_id j := by
    change (σ.obj j).obj.map (x.map (𝟙 j)) ≫ (σ.map (𝟙 j)).hom.app (x.obj j) = 𝟙 _
    rw [σ.map_id, x.map_id]
    simp
  map_comp {j j' j''} g h := by
    change (σ.obj j).obj.map (x.map (g ≫ h)) ≫ (σ.map (g ≫ h)).hom.app (x.obj j'') =
      ((σ.obj j).obj.map (x.map g) ≫ (σ.map g).hom.app (x.obj j')) ≫
        ((σ.obj j').obj.map (x.map h) ≫ (σ.map h).hom.app (x.obj j''))
    rw [σ.map_comp, x.map_comp, Functor.map_comp]
    change _ ≫ ((σ.map g).hom ≫ (σ.map h).hom).app _ = _
    rw [NatTrans.comp_app]
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact (σ.map g).hom.naturality (x.map h)

variable (W V)

/-- The nerve of evaluation `N A ⊗ N(RelAll) ⟶ N B`. -/
def evNAll : nerve A ⊗ nerve (RelAll W V) ⟶ nerve B where
  app _ := TypeCat.ofHom fun x => evalAll x.1 x.2
  naturality _ _ _ := rfl

lemma evNAll_yoneda {n : ℕ} (g : (Δ[n] : SSet.{max u v}) ⟶ nerve A)
    (h : (Δ[n] : SSet.{max u v}) ⟶ nerve (RelAll W V)) :
    SSet.yonedaEquiv (lift g h ≫ evNAll W V) =
      evalAll (SSet.yonedaEquiv g : ComposableArrows A n) (SSet.yonedaEquiv h) := rfl

variable [V.IsMultiplicative]

variable {W V}

variable (W V)

variable [W.IsMultiplicative]

variable {W V}

end Generic

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
