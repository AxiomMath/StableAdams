module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.Components
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Marked full functor subobjects and classes

For a simplicial set `A`, a set `W ⊆ A₁` of edges and a quasicategory `E`:

* `E^A_W ⊆ E^A` (`markedFun A W E`): the full simplicial subset on the maps carrying every member of
  `W` to an equivalence edge (a simplex belongs iff all its vertices do);
* `[A, E]_J` (`JClasses A E`): the object-isomorphism classes of `h₂(E^A)`, equivalently
  (`core_π₀_iff`) the components of the Kan core `(E^A)^≃`;
* the subset of classes represented in `E^A_W` (`JClassesW`).

The marking need not be saturated; empty `A` and empty `W` are allowed.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace MarkedFun

open SSet FunComplex QCat Core

variable (A : SSet.{u}) (W : Set (A _⦋1⦌)) (E : SSet.{u}) [E.Quasicategory]

/-- The vertex `k` of an `n`-simplex of `E^A`: the restriction `A ⊗ Δ[0] → E`. -/
def vertexAt {U : SimplexCategoryᵒᵖ} (σ : (Fun A E).obj U) (k : Fin (U.unop.len + 1)) : (Fun A E) _⦋0⦌ :=
  (Fun A E).map (SimplexCategory.const ⦋0⦌ U.unop k).op σ

lemma vertexAt_map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (σ : (Fun A E).obj U) (k : Fin (V.unop.len + 1)) :
    vertexAt A E ((Fun A E).map θ σ) k = vertexAt A E σ (θ.unop.toOrderHom k) := by
  unfold vertexAt
  rw [← Functor.map_comp_apply]
  congr 2

/-- The value of a vertex `f : A ⊗ Δ[0] → E` on an edge `w` of `A`. -/
def onEdge (f : (Fun A E) _⦋0⦌) (w : A _⦋1⦌) : E _⦋1⦌ :=
  f.app _ ((w, (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.const 0 0 _)) :
    (A ⊗ Δ[0] : SSet.{u}).obj (op ⦋1⦌))

/-- A vertex carries the marked edges to equivalence edges. -/
def IsMarked (f : (Fun A E) _⦋0⦌) : Prop := ∀ w ∈ W, IsEquivEdge (SSet.Edge.mk' (onEdge A E f w))

/-- **`E^A_W`**: the full simplicial subset of `E^A` on the marked vertices. -/
def markedFun : (Fun A E).Subcomplex where
  obj U := {σ | ∀ k, IsMarked A W E (vertexAt A E σ k)}
  map θ σ hσ k := by
    change IsMarked A W E (vertexAt A E ((Fun A E).map θ σ) k)
    rw [vertexAt_map]
    exact hσ _

/-- **`[A, E]_J`**: the object-isomorphism classes of `h₂(E^A)`. -/
def JClasses : Type u := Quotient (isIsomorphicSetoid (h2 (Fun A E)))

/-- The class of a vertex of `E^A`. -/
noncomputable def jClass (f : (Fun A E) _⦋0⦌) : JClasses A E :=
  Quotient.mk _ (Truncated.HomotopyCategory₂.mk (X := (truncation 2).obj (Fun A E)) f)

/-- The classes represented in `E^A_W`. -/
def JClassesW : Set (JClasses A E) := {c | ∃ f, IsMarked A W E f ∧ jClass A E f = c}

/-- **The classes are the components of the Kan core**: two vertices have the same class iff they lie
in the same component of `(E^A)^≃`. -/
theorem jClass_eq_iff (f g : (Fun A E) _⦋0⦌) :
    jClass A E f = jClass A E g ↔ SSet.π₀.mk (cv f) = SSet.π₀.mk (cv g) := by
  rw [core_π₀_iff]
  unfold jClass
  exact Quotient.eq

end MarkedFun

end StableAdams.SectionedFibrationClassification
