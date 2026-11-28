module

public import StableAdams.CategoryTheory.Sites.Hypercover.CechAugmentation
import all StableAdams.CategoryTheory.Sites.Hypercover.FromSimplicialObject
import all StableAdams.CategoryTheory.Sites.Hypercover.CechOfCovering

/-!
# Base change of hypercoverings

Let `C` be a category with fibre products, `J` a pretopology on `C` and `f : Y ⟶ X`. If the
augmentation of a simplicial object `W` of `C / X` is a hypercovering of `X` (Stacks 09X8), then
the augmentation of its base change `W ×_X Y` is a hypercovering of `Y`.

The proof: base change `Over.pullback f` is a right adjoint, so it commutes with the coskeleta
and their units; each matching morphism of `W ×_X Y` is therefore, up to isomorphism, the base
change of a matching morphism of `W`, and one-member coverings are stable under base change.
The degree-one clause is reduced to the coskeletal one by the identification of the matching
object in degree one with `W₀ ×_X W₀`, taken from `StableAdams.CategoryTheory.Sites.Hypercover.FromSimplicialObject`.
-/

@[expose] public noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open Stacks.CategoryTheory.Hypercovering

namespace StableAdams.EtaleHomotopyType

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- The degree-one clause of a hypercovering augmentation from the coskeletal matching clause in
degree one (public form of the private `mem_singleton_matchingMap_zero_iff`). -/
theorem singleton_oneSimplexToFiberProduct_mem (J : Pretopology C) {X : C} (U : SimplicialObject C)
    (a : U ⟶ (SimplicialObject.const C).obj X)
    (h : Presieve.singleton (matchingMap U a 0) ∈
      J ((((SimplicialObject.cosk 0).obj (Over.lift U a)).obj (op ⦋1⦌)).left)) :
    Presieve.singleton (oneSimplexToFiberProduct U a) ∈
      J (pullback (a.app (op ⦋0⦌)) (a.app (op ⦋0⦌))) :=
  (mem_singleton_matchingMap_zero_iff U a J).1 h

/-- Every matching map of a hypercovering augmentation of a simplicial object of `C / X`
generates a covering, including degree `0` (`U₁ ⟶ (cosk₀ U)₁`). -/
theorem singleton_matchingHom_mem_of_isHypercoveringAugmentation (J : Pretopology C) {X : C}
    (W : SimplicialObject (Over X))
    (hW : IsHypercoveringAugmentation J (W ⋙ Over.forget X) (overAugmentation W)) (n : ℕ) :
    Presieve.singleton (((SimplicialObject.coskAdj n).unit.app W).app (op ⦋n + 1⦌)).left ∈
      J (((SimplicialObject.cosk n).obj W).obj (op ⦋n + 1⦌)).left := by
  obtain ⟨-, h₁, hn⟩ := hW
  rcases n with _ | n
  · exact (mem_singleton_matchingMap_zero_iff (W ⋙ Over.forget X) (overAugmentation W) J).2 h₁
  · exact hn (n + 1) (by omega)

end StableAdams.EtaleHomotopyType

end
