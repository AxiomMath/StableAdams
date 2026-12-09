module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.BisimplicialSet
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The ladder homotopy between `N F ∘ diag v` and `diag w`

A diagonal `n`-simplex `(a, u, b)` of `W F` gives the natural transformation
`η : a ⋙ F ⟶ b`, `η_i = F(a_{i,n}) ≫ u ≫ b_{0,i}`. For a flag `ε : [n] ⟶ [1]` the homotopy takes
the value `i ↦ (i, ε(i))` composed with the functor `[n] × [1] ⥤ B` of `η`: the vertices are
`F(a_i)` where `ε(i) = 0` and `b_i` where `ε(i) = 1`, and an arrow crossing from `i` to `j` is
`F(a_{i,j}) ≫ η_j = F(a_{i,n}) ≫ u ≫ b_{0,j}`. Its endpoints are `N F ∘ diag v` and `diag w`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace CommaNerve

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Bisimplicial SSet

/-! ### The functor `C × [1] ⥤ D` of a natural transformation (any universes) -/

section Flag

variable {C D : Type*} [Category C] [Category D] {G H : C ⥤ D}

/-- The natural transformation `η` as a functor `C ⥤ (Fin 2 ⥤ D)`. -/
@[simps]
def flagArrows (η : G ⟶ H) : C ⥤ ComposableArrows D 1 where
  obj x := ComposableArrows.mk₁ (η.app x)
  map f := ComposableArrows.homMk₁ (G.map f) (H.map f) (by simp)
  map_id x := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- The functor `C × [1] ⥤ D` determined by `η`. -/
def flagFunctor (η : G ⟶ H) : C × Fin 2 ⥤ D :=
  Functor.uncurry.obj (flagArrows η)

end Flag

variable {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B)

/-- The transformation `η : a ⋙ F ⟶ b`, `η_i = F(a_{i,n}) ≫ u ≫ b_{0,i}`, of a diagonal cell. -/
@[simps]
def eta {n : SimplexCategory} (c : Cell F n n) : c.a ⋙ F ⟶ c.b where
  app i := F.map (c.a.map (homOfLE (Fin.le_last i))) ≫ c.u ≫ c.b.map (homOfLE (Fin.zero_le i))
  naturality i j g := by
    change F.map (c.a.map g) ≫ F.map (c.a.map (homOfLE _)) ≫ c.u ≫ c.b.map (homOfLE _) =
      (F.map (c.a.map (homOfLE _)) ≫ c.u ≫ c.b.map (homOfLE _)) ≫ c.b.map g
    rw [← F.map_comp_assoc, chain_map_comp, Category.assoc, Category.assoc, chain_map_comp]

lemma ladder_aux {n : ℕ} (a : ComposableArrows A n) (b : ComposableArrows B n)
    (u : F.obj (a.obj (Fin.last n)) ⟶ b.obj 0) {i k l j : Fin (n + 1)} (f₁ : i ⟶ k)
    (f₂ : k ⟶ Fin.last n) (f₃ : 0 ⟶ l) (f₄ : l ⟶ j) (f₅ : i ⟶ Fin.last n) (f₆ : 0 ⟶ j) :
    F.map (a.map f₁) ≫ (F.map (a.map f₂) ≫ u ≫ b.map f₃) ≫ b.map f₄ =
      F.map (a.map f₅) ≫ u ≫ b.map f₆ := by
  simp only [Category.assoc]
  rw [← F.map_comp_assoc, chain_map_comp, chain_map_comp]

lemma eta_diag {p p' : SimplexCategory} (δ : p' ⟶ p) (c : Cell F p p) :
    eta F (hmap F δ (vmap F δ c)) =
      Functor.whiskerLeft (SimplexCategory.toCat.map δ).toFunctor (eta F c) := by
  ext i
  exact ladder_aux F c.a c.b c.u _ _ _ _ _ _

/-- The value of the ladder homotopy on a diagonal cell and a flag. -/
def ladder {n : SimplexCategory} (c : Cell F n n) (ε : Fin (n.len + 1) →o Fin 2) :
    ComposableArrows B n.len :=
  Functor.prod' (𝟭 _) ε.monotone.functor ⋙ flagFunctor (eta F c)

lemma ladder_map {p p' : SimplexCategory} (δ : p' ⟶ p) (c : Cell F p p)
    (ε : Fin (p.len + 1) →o Fin 2) :
    ladder F (hmap F δ (vmap F δ c)) (ε.comp δ.toOrderHom) = (nerve B).map δ.op (ladder F c ε) := by
  unfold ladder
  rw [eta_diag]
  rfl

/-- **The ladder homotopy** `diag W ⊗ Δ[1] ⟶ N B`. -/
def homot : diag.obj (W F) ⊗ Δ[1] ⟶ nerve B where
  app n := ↾fun z => ladder F (n := n.unop) z.1 (stdSimplex.objEquiv z.2).toOrderHom
  naturality n m δ := by
    ext z
    exact ladder_map F δ.unop z.1 _

lemma ladder_zero {n : SimplexCategory} (c : Cell F n n) :
    ladder F c (OrderHom.const _ 0) = c.a ⋙ F := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j g => ?_)
  change ((flagArrows (eta F c)).map g).app (0 : Fin 2) ≫
    (ComposableArrows.mk₁ ((eta F c).app j)).map (𝟙 (0 : Fin 2)) =
      eqToHom rfl ≫ F.map (c.a.map g) ≫ eqToHom rfl
  simp
  exact Category.comp_id _

lemma ladder_one {n : SimplexCategory} (c : Cell F n n) :
    ladder F c (OrderHom.const _ 1) = c.b := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j g => ?_)
  change ((flagArrows (eta F c)).map g).app (1 : Fin 2) ≫
    (ComposableArrows.mk₁ ((eta F c).app j)).map (𝟙 (1 : Fin 2)) =
      eqToHom rfl ≫ c.b.map g ≫ eqToHom rfl
  simp
  exact Category.comp_id _

/-- The `0`-end of the ladder homotopy is `N F ∘ diag v`. -/
theorem ι₀_homot : ι₀ ≫ homot F = (diag.map (augV F) ≫ (diagConstNA (A := A)).hom) ≫ nerveMap F := by
  ext n c
  exact ladder_zero F (n := n.unop) c

/-- The `1`-end of the ladder homotopy is `diag w`. -/
theorem ι₁_homot : ι₁ ≫ homot F = diag.map (augW F) ≫ (diagConstNB (B := B)).hom := by
  ext n c
  exact ladder_one F (n := n.unop) c

end CommaNerve

end StableAdams.ArithmeticFractureSquare
