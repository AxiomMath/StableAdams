module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Defs
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory
import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentInverse
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Marked edges of the coherent nerve are exactly its equivalence edges

For a locally Kan simplicial category `C`, an edge of the quasicategory `N_hc C` is an equivalence edge
(its class in `h₂ N_hc C` is invertible) iff its vertex arrow is invertible in `π₀ C`.

* If the edge `e` is marked, the outer horn `Λ^0[2]` with `01 = e`, `02 = 1` and the outer horn
  `Λ^2[2]` with `12 = e`, `02 = 1` fill (the outer fillers use only the marked edge), giving a right and a
  left inverse of `[e]` in `h₂`.
* If `e` is an equivalence edge, the two inverse triangles of `e` and the triangle compatibility of vertex
  arrows make `[f_e]` have a right and a left inverse in `π₀ C`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CohEq

universe w v u

open SSet Binerve SimpComp QCat

/-! ### Generic facts -/

private lemma sm_eq {a b c : SimplexCategory} {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b} {g' : b ⟶ c}
    (h : f ≫ g = f' ≫ g') : SSet.stdSimplex.{w}.map f ≫ SSet.stdSimplex.map g =
      SSet.stdSimplex.map f' ≫ SSet.stdSimplex.map g' := by
  rw [← Functor.map_comp, ← Functor.map_comp, h]

private lemma J0 : stdSimplex.{w}.δ (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 _ := by
  change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = _
  rw [← Functor.map_comp]
  have : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ := by
    ext j : 3; fin_cases j; all_goals rfl
  rw [this, CategoryTheory.Functor.map_id]

private lemma Jδ12 : stdSimplex.{w}.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
  sm_eq (by ext j : 3; fin_cases j <;> rfl)

private lemma Jδ02 : stdSimplex.{w}.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
  sm_eq (by ext j : 3; fin_cases j <;> rfl)

/-- **Two-sided inverse triangles** (with possibly different inverses) give an equivalence edge. -/
lemma isEquivEdge_of_two {Y : SSet.{w}} [Y.Quasicategory] (e g g' : (Δ[1] : SSet.{w}) ⟶ Y) (α β : (Δ[2] : SSet.{w}) ⟶ Y)
    (h₁ : stdSimplex.δ 2 ≫ α = e) (h₂ : stdSimplex.δ 0 ≫ α = g)
    (h₃ : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e)
    (h₄ : stdSimplex.δ 2 ≫ β = g') (h₅ : stdSimplex.δ 0 ≫ β = e)
    (h₆ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e) :
    IsEquivEdge (SSet.Edge.mk' (yonedaEquiv e)) := by
  have hd : ∀ {k : ℕ} (i : Fin (k + 2)) (g : (Δ[k + 1] : SSet.{w}) ⟶ Y),
      yonedaEquiv (stdSimplex.δ i ≫ g) = Y.δ i (yonedaEquiv g) := fun i g =>
    (SSet.yonedaEquiv_naturality (SimplexCategory.δ i) g).symm
  have hs : ∀ {k : ℕ} (i : Fin (k + 1)) (g : (Δ[k] : SSet.{w}) ⟶ Y),
      yonedaEquiv (stdSimplex.σ i ≫ g) = Y.σ i (yonedaEquiv g) := fun i g =>
    (SSet.yonedaEquiv_naturality (SimplexCategory.σ i) g).symm
  let e' := yonedaEquiv e
  have hsrc : Y.δ 1 (yonedaEquiv g) = Y.δ 0 e' := by
    rw [← hd, ← h₂, ← Category.assoc, SimpComp.δ1_δ0, Category.assoc, h₁, hd]
  have htgt : Y.δ 0 (yonedaEquiv g) = Y.δ 1 e' := by
    rw [← hd, ← h₂, ← Category.assoc, SimpComp.δ0_δ0, Category.assoc, h₃, ← Category.assoc,
      SimpComp.δ0_σ0, Category.id_comp, hd]
  have hsrc' : Y.δ 1 (yonedaEquiv g') = Y.δ 0 e' := by
    rw [← hd, ← h₄, ← Category.assoc, Jδ12, Category.assoc, h₆, ← Category.assoc, J0, Category.id_comp, hd]
  have htgt' : Y.δ 0 (yonedaEquiv g') = Y.δ 1 e' := by
    rw [← hd, ← h₄, ← Category.assoc, Jδ02, Category.assoc, h₅, hd]
  let G : Y.Edge (Y.δ 0 e') (Y.δ 1 e') := SSet.Edge.mk (yonedaEquiv g) hsrc htgt
  let G' : Y.Edge (Y.δ 0 e') (Y.δ 1 e') := SSet.Edge.mk (yonedaEquiv g') hsrc' htgt'
  have t1 : cls (SSet.Edge.mk' e') ≫ cls G = 𝟙 _ := by
    rw [← cls_id]
    refine (tri_iff _ _ _).1 ⟨SSet.Edge.CompStruct.mk (yonedaEquiv α) ?_ ?_ ?_⟩
    · rw [← hd, h₁]; rfl
    · rw [← hd, h₂]; rfl
    · rw [← hd, h₃, hs, hd]; rfl
  have t2 : cls G' ≫ cls (SSet.Edge.mk' e') = 𝟙 _ := by
    rw [← cls_id]
    refine (tri_iff _ _ _).1 ⟨SSet.Edge.CompStruct.mk (yonedaEquiv β) ?_ ?_ ?_⟩
    · rw [← hd, h₄]; rfl
    · rw [← hd, h₅]; rfl
    · rw [← hd, h₆, hs, hd]; rfl
  change IsIso (cls (SSet.Edge.mk' e'))
  refine ⟨⟨cls G, t1, ?_⟩⟩
  calc cls G ≫ cls (SSet.Edge.mk' e') = (cls G' ≫ cls (SSet.Edge.mk' e')) ≫ cls G ≫ cls (SSet.Edge.mk' e') := by
        rw [t2, Category.id_comp]
    _ = cls G' ≫ (cls (SSet.Edge.mk' e') ≫ cls G) ≫ cls (SSet.Edge.mk' e') := by simp only [Category.assoc]
    _ = 𝟙 _ := by rw [t1, Category.id_comp, t2]

/-! ### Triangles with prescribed faces -/

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-! ### Equivalence edges are marked -/

end CohEq

end StableAdams.SectionedFibrationClassification
