module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Basic
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial model data with coherent tensor comparisons

The chosen comparisons `A ⊗ (K × L) ≅ (A ⊗ K) ⊗ L` and
`A ⊗ Δ[0] ≅ A` of `SimplicialModelData` are required to be the ones induced by the tensor
adjunction `(A ⊗ K ⟶ B) ≃ (K ⟶ Map(A, B))`:

* unit: transporting `f : A ⟶ B` along `A ⊗ Δ[0] ≅ A` and the adjunction gives the vertex
  `Δ[0] ⟶ Map(A, B)` of `f` (`eHomEquiv`);
* associativity: for `g : (A ⊗ K) ⊗ L ⟶ B`, the adjoint `K × L ⟶ Map(A, B)` of
  `g ∘ (A ⊗ (K × L) ≅ (A ⊗ K) ⊗ L)` is the composite of `K ⟶ Map(A, A ⊗ K)` (the adjoint of the
  identity) with the adjoint `L ⟶ Map(A ⊗ K, B)` of `g`, under enriched composition.

`SimplicialModelData'` extends `SimplicialModelData` by these two laws.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  SimplicialCategory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex

variable {M : Type u} [Category.{v} M]

/-- The coevaluation `K ⟶ Map(A, A ⊗ K)`: the adjoint of the identity of `A ⊗ K`. -/
noncomputable def tensorCoev [ModelCategory M] [SimplicialCategory M]
    (D : SimplicialModelData M) (A : M) (K : SSet.{v}) :
    K ⟶ sHom A ((D.tensor.obj A).obj K) :=
  D.tensorEquiv A _ K (𝟙 _)

variable (M)

/-- **Simplicial model data whose tensor associativity and unit comparisons are those of the
adjunctions.** -/
structure SimplicialModelData' [ModelCategory M] [SimplicialCategory M] extends
    SimplicialModelData M where
  /-- the unit comparison `A ⊗ Δ[0] ≅ A` corresponds, under the adjunction, to the vertex of
  each map -/
  tensorUnit_compat (A B : M) (f : A ⟶ B) :
    tensorEquiv A B (𝟙_ SSet.{v}) ((tensorUnit A).hom ≫ f) = eHomEquiv SSet.{v} f
  /-- the associativity comparison `A ⊗ (K × L) ≅ (A ⊗ K) ⊗ L` corresponds, under the
  adjunction, to enriched composition with the coevaluation -/
  tensorAssoc_compat (A B : M) (K L : SSet.{v})
      (g : (tensor.obj ((tensor.obj A).obj K)).obj L ⟶ B) :
    tensorEquiv A B (K ⊗ L) ((tensorAssoc A K L).hom ≫ g) =
      (K ◁ tensorEquiv _ B L g) ≫ (tensorCoev toSimplicialModelData A K ▷ _) ≫
        eComp SSet.{v} A _ B

variable {M}

attribute [local instance] KanQuillen.modelCategory

end StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback
