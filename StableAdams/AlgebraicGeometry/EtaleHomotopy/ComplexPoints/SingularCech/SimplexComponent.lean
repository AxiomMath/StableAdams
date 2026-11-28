module

public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The component of a singular simplex of complex points

* `ptEval s : Pt s → X`, `x ↦ x(∗)`, is continuous for the analytic topology (`continuous_ptEval`), from
  the openness of the points landing in a Zariski open (`isOpen_setOf_mem`);
* `simplexComp`: a singular simplex of `P(X)` goes to the Zariski connected component of the image of
  any of its points; independence of the chosen point is the connectedness of the topological simplex
  (`simplexComp_eq`).

No comparison of analytic and Zariski connected components is used.
-/

open CategoryTheory AlgebraicGeometry Opposite Simplicial Topology

namespace StableAdams.AlgebraicPermutativeCategories

section eval

variable {X : Scheme.{0}} (s : X ⟶ SpecC)

/-- Evaluation of a complex point at the point of `Spec ℂ`. -/
noncomputable def ptEval (x : Pt s) : X := x.1 default

/-- **Evaluation into the underlying space of the scheme is continuous** for the analytic topology. -/
theorem continuous_ptEval : Continuous (ptEval s) := by
  rw [continuous_def]
  intro O hO
  exact isOpen_setOf_mem s ⟨O, hO⟩

lemma ptEval_map {Y : Scheme.{0}} {t : Y ⟶ SpecC} (f : X ⟶ Y) (hf : f ≫ t = s) (x : Pt s) :
    ptEval t (Pt.map s f hf x) = f (ptEval s x) := rfl

end eval

/-- On a preconnected space, a continuous map has all its values in one connected component. -/
lemma connectedComponents_mk_eq {T Z : Type*} [TopologicalSpace T] [PreconnectedSpace T] [TopologicalSpace Z]
    {f : T → Z} (hf : Continuous f) (a b : T) :
    ConnectedComponents.mk (f a) = ConnectedComponents.mk (f b) := by
  rw [ConnectedComponents.coe_eq_coe']
  exact (isPreconnected_univ.image f hf.continuousOn).subset_connectedComponent ⟨b, trivial, rfl⟩
    ⟨a, trivial, rfl⟩

/-- The point of `P(X)` at a point of the topological simplex. -/
noncomputable def simplexAt {X : Over SpecC} {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj (ptFunctor.obj X)).obj n)
    (p : SimplexCategory.toTop.obj n.unop) : Pt X.hom :=
  ConcreteCategory.hom σ.down p

lemma continuous_simplexAt {X : Over SpecC} {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj (ptFunctor.obj X)).obj n) :
    Continuous (simplexAt σ) :=
  σ.down.hom.continuous

/-- The component of a singular simplex of `P(X)`, at a chosen point of the topological simplex. -/
noncomputable def simplexComp (X : Over SpecC) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (ptFunctor.obj X)).obj n) : _root_.ConnectedComponents X.left :=
  ConnectedComponents.mk (ptEval X.hom (simplexAt σ (Classical.arbitrary (SimplexCategory.toTop.obj n.unop))))

/-- **Independence of the vertex**: every point of the simplex gives the same component. -/
theorem simplexComp_eq (X : Over SpecC) (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj (ptFunctor.obj X)).obj n)
    (p : SimplexCategory.toTop.obj n.unop) :
    simplexComp X n σ = ConnectedComponents.mk (ptEval X.hom (simplexAt σ p)) :=
  connectedComponents_mk_eq (T := SimplexCategory.toTop.obj n.unop)
    ((continuous_ptEval X.hom).comp (continuous_simplexAt σ)) _ _

end StableAdams.AlgebraicPermutativeCategories
