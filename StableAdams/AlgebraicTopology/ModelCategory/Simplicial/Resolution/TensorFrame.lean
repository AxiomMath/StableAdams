module

public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.StdSimplex
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial preliminaries for tensor and cotensor frames

* `mono_stdSimplex_map`: `Δ[-]` sends monomorphisms of the simplex category to monomorphisms;
* `vertex0 n : [0] ⟶ [n]`, the vertex `0`: it is a monomorphism, and `Δ[0] ⟶ Δ[n]` is a weak
  equivalence (`isWeakEquivalence_stdSimplex_vertex0`);
* `d1`, `d0 : [0] ⟶ [1]`: the vertices `0` and `1` of `[1]`;
* `ptIsoUnit : Δ[0] ≅ 𝟙_ SSet`, and `mapRestr i B : Map(A', B) ⟶ Map(A, B)`, the restriction along
  `i : A ⟶ A'` in a simplicial category.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  SimplicialCategory MorphismProperty

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

/-! ### Simplicial facts -/

lemma mono_stdSimplex_map {m n : SimplexCategory} (f : m ⟶ n) [Mono f] :
    Mono (SSet.stdSimplex.{v}.map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [CategoryTheory.mono_iff_injective]
  intro x y h
  apply SSet.stdSimplex.objEquiv.injective
  have h' : SSet.stdSimplex.objEquiv x ≫ f = SSet.stdSimplex.objEquiv y ≫ f :=
    congrArg SSet.stdSimplex.objEquiv h
  exact (cancel_mono f).1 h'

/-- The vertex `0 : [0] ⟶ [n]`. -/
def vertex0 (n : SimplexCategory) : ⦋0⦌ ⟶ n := SimplexCategory.const ⦋0⦌ n 0

lemma hom_to_zero_ext {n : SimplexCategory} (f g : n ⟶ ⦋0⦌) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))

instance mono_vertex0 (n : SimplexCategory) : Mono (vertex0 n) := by
  rw [SimplexCategory.mono_iff_injective]
  intro a b _
  exact Subsingleton.elim (α := Fin 1) _ _

/-- The vertex `0` of `[1]`, i.e. the face `δ 1 : [0] ⟶ [1]`. -/
def d1 : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 1

/-- The vertex `1` of `[1]`, i.e. the face `δ 0 : [0] ⟶ [1]`. -/
def d0 : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 0

lemma δ1_apply : ∀ a : Fin 1, (SimplexCategory.δ (n := 0) (1 : Fin 2)).toOrderHom a = 0 := by
  decide

lemma δ0_apply : ∀ a : Fin 1, (SimplexCategory.δ (n := 0) (0 : Fin 2)).toOrderHom a = 1 := by
  decide

attribute [local instance] KanQuillen.modelCategory in
lemma isWeakEquivalence_stdSimplex_vertex0 (n : SimplexCategory) :
    SSetW.IsWeakEquivalence (SSet.stdSimplex.{v}.map (vertex0 n)) :=
  isWeakEquivalence_stdSimplex_map _

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]

namespace SimplicialModelData

/-! ### Units -/

/-- `Δ[0] ≅ 𝟙_ SSet`. -/
noncomputable def ptIsoUnit : SSet.stdSimplex.{v}.obj ⦋0⦌ ≅ 𝟙_ SSet.{v} :=
  SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
    CartesianMonoidalCategory.isTerminalTensorUnit

/-! ### Restriction of mapping complexes -/

/-- Restriction `Map(A', B) ⟶ Map(A, B)` along `i : A ⟶ A'`, typed with `sHom`. -/
noncomputable abbrev mapRestr {A A' : M} (i : A ⟶ A') (B : M) : sHom A' B ⟶ sHom A B :=
  ((sHomFunctor M).map i.op).app B

end SimplicialModelData

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
