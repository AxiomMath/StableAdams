module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.ClassificationDiagram.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JHomotopyOfEdge
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.StdSimplex
import StableAdams.AlgebraicTopology.Quasicategory.Functor.PointwiseEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The spine fiber over a vertex string is the product of the full mapping spaces

For a quasicategory `X` and a string `x₀, …, x_{k+1}` of vertices, the strict fiber of the core
`𝓕(Sp[k+1], X)` over that string (maps `Sp[k+1] × Δ[q] → X` constant at `x_j` on each vertex `j`) is
isomorphic to the literal product `∏ᵢ Map_X(xᵢ, x_{i+1})` of the full mapping spaces: restrict to the
consecutive edges, and conversely glue a compatible family (the strict Segal gluing of the spine).
Every vertical edge over a vertex is constant, so the core condition is automatic.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace SpineFib

open SSet FunComplex QCat Core MarkedY MappingSpace

variable (X : SSet.{u}) [X.Quasicategory]

/-- The equivalence edges. -/
def EqS : Set (X _⦋1⦌) := {e | IsEquivEdge (SSet.Edge.mk' e)}

omit [X.Quasicategory] in
lemma toPt_yoneda {A : SSet.{u}} (a : A _⦋0⦌) :
    RelNerve.toPt (Δ[1] : SSet.{u}) ≫ SSet.yonedaEquiv.symm a = SSet.const a := by
  ext U t
  change A.map _ a = A.map _ a
  congr 3

/-- **Core simplices are the marked ones** (pointwise criterion). -/
lemma mem_core_iff_ys {A : SSet.{u}} {U : SimplexCategoryᵒᵖ} (f : (Fun A X).obj U) :
    f ∈ (core (Fun A X)).obj U ↔ ∀ a e, restrEdge f a e ∈ EqS X := by
  have key : ∀ (a : A _⦋0⦌) (α : ⦋1⦌ ⟶ U.unop),
      (PW.evalAt a).app _ ((Fun A X).map α.op f) = restrEdge f a (stdSimplex.objEquiv.symm α) := by
    intro a α
    let f' : A ⊗ SSet.stdSimplex.obj U.unop ⟶ X := f
    change SSet.yonedaEquiv (lift (RelNerve.toPt _ ≫ SSet.yonedaEquiv.symm a) (𝟙 _) ≫
        (A ◁ SSet.stdSimplex.map α) ≫ f') = SSet.yonedaEquiv (lift (SSet.const a)
          (SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm α)) ≫ f')
    have hl : lift (RelNerve.toPt _ ≫ SSet.yonedaEquiv.symm a) (𝟙 _) ≫ (A ◁ SSet.stdSimplex.map α) =
        lift (SSet.const a) (SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm α)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst, toPt_yoneda]
      · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd, lift_snd, Category.id_comp,
          CTest.yoneda_symm_stdSimplex, Equiv.apply_symm_apply]
    rw [← Category.assoc, hl]
  constructor
  · intro h a e
    have := (PW.isEquivEdge_fun_iff _).1 (h (stdSimplex.objEquiv e)) a
    rw [key, Equiv.symm_apply_apply] at this
    exact this
  · intro h α
    refine (PW.isEquivEdge_fun_iff _).2 fun a => ?_
    rw [key]
    exact h a _

variable {k : ℕ} (x : Fin (k + 2) → X _⦋0⦌)

omit [X.Quasicategory] in
lemma endIncl_swap {U : SimplexCategory} (b : Fin 2) :
    endIncl U b ≫ (β_ (SSet.stdSimplex.obj U) (Δ[1] : SSet.{u})).hom =
      lift (RelNerve.toPt _) (𝟙 _) ≫ (v1.{u} b ▷ SSet.stdSimplex.obj U) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst, endIncl, lift_snd, Category.assoc,
      whiskerRight_fst, ← Category.assoc, lift_fst]
    apply FFB.ext_vertices
    intro y
    apply FFB.vertex_ext
    rfl
  · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd, endIncl, lift_fst, Category.assoc,
      whiskerRight_snd, lift_snd]

end SpineFib

end StableAdams.SectionedFibrationClassification
