module

public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The nerve of a natural transformation

`nerveHomotopy η`: the nerve of a natural transformation `η : F ⟶ G` is a simplicial homotopy
`N A ⊗ Δ[1] ⟶ N B` from `N F` to `N G` (`ι₀_nerveHomotopy`, `ι₁_nerveHomotopy`; written
directions, no reversal of `Δ[1]`).

The file also records the terminal object `zOp n` of `Δ/[n]` (as an object of the opposite
category) with the unique arrows `toTerm'` into it, and the nerves of constant and identity
functors (`nerveMap_const`, `nerveMap_id'`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u v

namespace StableAdams.GammaSpaceHomotopyTheory.NerveNatTransHomotopy

/-! ### The nerve of a natural transformation -/

section NerveHomotopy

variable {A B : Type u} [Category.{u} A] [Category.{u} B] {F G : A ⥤ B} (η : F ⟶ G)

/-- `a ↦ (η_a : F a ⟶ G a)`. -/
def natArrow : A ⥤ ComposableArrows B 1 where
  obj a := ComposableArrows.mk₁ (η.app a)
  map f := ComposableArrows.homMk₁ (F.map f) (G.map f) (η.naturality f).symm
  map_id _ := ComposableArrows.hom_ext₁ (F.map_id _) (G.map_id _)
  map_comp _ _ := ComposableArrows.hom_ext₁ (F.map_comp _ _) (G.map_comp _ _)

/-- **The nerve homotopy of a natural transformation** `N A ⊗ Δ[1] ⟶ N B`. -/
def nerveHomotopy : nerve A ⊗ Δ[1] ⟶ nerve B where
  app _ := TypeCat.ofHom fun z =>
    Functor.prod' z.1 (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone.functor ⋙
      Functor.uncurry.obj (natArrow η)
  naturality _ _ _ := rfl

lemma ι₀_nerveHomotopy : SSet.ι₀ ≫ nerveHomotopy η = nerveMap F := by
  ext q x
  refine CategoryTheory.Functor.ext (fun j => rfl) (fun j j' h => ?_)
  repeat erw [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  change ((natArrow η).map (x.map h)).app 0 ≫ ((natArrow η).obj (x.obj j')).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

lemma ι₁_nerveHomotopy : SSet.ι₁ ≫ nerveHomotopy η = nerveMap G := by
  ext q x
  refine CategoryTheory.Functor.ext (fun j => rfl) (fun j j' h => ?_)
  repeat erw [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  change ((natArrow η).map (x.map h)).app 1 ≫ ((natArrow η).obj (x.obj j')).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end NerveHomotopy

/-! ### Constant maps and `SSet.uliftFunctor` -/

section Lift

variable {X Y : SSet.{0}}

lemma ulift_const (x₀ : X _⦋0⦌) :
    SSet.uliftFunctor.{u, 0}.map (SSet.const (X := Y) x₀) = SSet.const (ULift.up x₀) := rfl

end Lift

/-! ### The terminal object of `Δ/[n]` -/

noncomputable section

/-- The terminal object `1_{[n]}` of `Δ/[n]`, initial in the opposite. -/
abbrev zOp (n : SimplexCategory) : (Over n)ᵒᵖ := op (Over.mk (𝟙 n))

lemma nerveMap_const {A : Type} [Category.{0} A] (a : A) :
    nerveMap ((Functor.const A).obj a) = SSet.const (ComposableArrows.mk₀ a) := rfl

lemma nerveMap_id' {A : Type} [Category.{0} A] : nerveMap (𝟭 A) = 𝟙 (nerve A) := rfl

/-- The unique arrow `x ⟶ 1_{[n]}`. -/
abbrev toTerm' {n : SimplexCategory} (x : Over n) : x ⟶ Over.mk (𝟙 n) :=
  (Over.mkIdTerminal (X := n)).from x

end

end StableAdams.GammaSpaceHomotopyTheory.NerveNatTransHomotopy
