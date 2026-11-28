module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JInverse
import StableAdams.AlgebraicTopology.Quasicategory.Functor.PointwiseEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The core enrichment of quasicategories: composition on cores

For simplicial sets `E, F, G`, composition of parameter families
`Fun E F ⊗ Fun F G ⟶ Fun E G`, `(f, g) ↦ ((e, t) ↦ g(f(e, t), t))`, and its restriction to the
cores `𝓕(E, F) ⊗ 𝓕(F, G) ⟶ 𝓕(E, G)` (an edge-level square argument: the diagonal of the square
`(s, t) ↦ g_t(f_s)` is the composite, its bottom edge is a postcomposite of `f` and its right edge a
precomposite of `g`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace QCatEnr

universe u

open SSet FunComplex QCat PW

/-- **Composition of parameter families** `(f, g) ↦ ((e, t) ↦ g(f(e, t), t))`. -/
def compF (E F G : SSet.{u}) : Fun E F ⊗ Fun F G ⟶ Fun E G where
  app U := ↾fun p => lift (p.1 : E ⊗ SSet.stdSimplex.obj U.unop ⟶ F) (snd _ _) ≫
    (p.2 : F ⊗ SSet.stdSimplex.obj U.unop ⟶ G)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨f, g⟩ := p
    let f' : E ⊗ SSet.stdSimplex.obj U.unop ⟶ F := f
    let g' : F ⊗ SSet.stdSimplex.obj U.unop ⟶ G := g
    have : lift ((E ◁ SSet.stdSimplex.map θ.unop) ≫ f') (snd _ _) ≫ (F ◁ SSet.stdSimplex.map θ.unop) ≫ g' =
        (E ◁ SSet.stdSimplex.map θ.unop) ≫ lift f' (snd _ _) ≫ g' := by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    exact this

lemma compF_app (E F G : SSet.{u}) {U : SimplexCategoryᵒᵖ} (f : (Fun E F).obj U) (g : (Fun F G).obj U) :
    (compF E F G).app U ((f, g) : (Fun E F ⊗ Fun F G : SSet.{u}).obj U) =
      lift (f : E ⊗ SSet.stdSimplex.obj U.unop ⟶ F) (snd _ _) ≫ (g : F ⊗ SSet.stdSimplex.obj U.unop ⟶ G) := rfl

/-- The vertex `i` of `Δ[1]`. -/
abbrev v1 (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := (SSet.stdSimplex.obj₀Equiv (n := 1)).symm i

/-- **The composite of two equivalence edges is an equivalence edge.** -/
theorem isEquivEdge_compF {E F G : SSet.{u}} [F.Quasicategory] [G.Quasicategory]
    (a : (Fun E F) _⦋1⦌) (b : (Fun F G) _⦋1⦌)
    (ha : IsEquivEdge (SSet.Edge.mk' a)) (hb : IsEquivEdge (SSet.Edge.mk' b)) :
    IsEquivEdge (SSet.Edge.mk' ((compF E F G).app _ ((a, b) : (Fun E F ⊗ Fun F G : SSet.{u}) _⦋1⦌))) := by
  let a' : E ⊗ Δ[1] ⟶ F := a
  let b' : F ⊗ Δ[1] ⟶ G := b
  let W : E ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ G :=
    lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ a') (snd _ _ ≫ snd _ _) ≫ b'
  let S := curryM W
  have Gε : ∀ ε₁ ε₂ : (Δ[1] : SSet.{u}) ⟶ Δ[1], (E ◁ lift ε₁ ε₂) ≫ W =
      lift (lift (fst _ _) (snd _ _ ≫ ε₁) ≫ a') (snd _ _ ≫ ε₂) ≫ b' := by
    intro ε₁ ε₂
    change (E ◁ lift ε₁ ε₂) ≫ lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ a') (snd _ _ ≫ snd _ _) ≫ b' = _
    rw [← Category.assoc]
    congr 1
  have hE : ∀ ε : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1], SSet.yonedaEquiv (ε ≫ S) = (E ◁ ε) ≫ W :=
    fun ε => curryM_edge W ε
  let s₁ := SSet.yonedaEquiv (T₁.{u} ≫ S)
  -- the three faces
  let b₀ : F ⟶ G := lift (𝟙 F) (SSet.const (v1 0)) ≫ b'
  let a₁ : E ⟶ F := lift (𝟙 E) (SSet.const (v1 1)) ≫ a'
  have f₂ : (Fun E G).δ 2 s₁ = (JInv.post b₀ E).app _ a := by
    rw [face_yoneda, ← Category.assoc, T₁_δ₂, hE, Gε]
    change _ = a' ≫ lift (𝟙 F) (SSet.const (v1 0)) ≫ b'
    rw [← Category.assoc]
    congr 1
  have f₀ : (Fun E G).δ 0 s₁ = (ProductCone.restr (X := G) a₁).app _ b := by
    rw [face_yoneda, ← Category.assoc, T₁_δ₀, hE, Gε]
    change _ = (a₁ ▷ _) ≫ b'
    congr 1
  have f₁ : (Fun E G).δ 1 s₁ = (compF E F G).app _ ((a, b) : (Fun E F ⊗ Fun F G : SSet.{u}) _⦋1⦌) := by
    rw [face_yoneda, ← Category.assoc, T₁_δ₁, hE, Gε, compF_app]
    congr 2
  have i₂ : IsEquivEdge (SSet.Edge.mk' ((Fun E G).δ 2 s₁)) := by
    rw [f₂]
    exact (isEquivEdge_congr ((SSet.Edge.mk' a).map (JInv.post b₀ E)) _ rfl).1 (isEquivEdge_map _ ha)
  have i₀ : IsEquivEdge (SSet.Edge.mk' ((Fun E G).δ 0 s₁)) := by
    rw [f₀]
    exact (isEquivEdge_congr ((SSet.Edge.mk' b).map (ProductCone.restr (X := G) a₁)) _ rfl).1
      (isEquivEdge_map _ hb)
  have := (Core.edges_two_of_three s₁).1 i₂ i₀
  rwa [f₁] at this

end QCatEnr

end StableAdams.SectionedFibrationClassification
