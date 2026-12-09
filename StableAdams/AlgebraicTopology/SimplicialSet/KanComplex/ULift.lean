module

public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplices of the universe lift of a simplicial set

`dnS`, `upS`: maps `Δ[n] ⟶ ulift X` (universe `max u v`) and `Δ[n] ⟶ X` correspond (`dnS_upS`,
`upS_dnS`), compatibly with precomposition by simplicial operators (`dnS_comp`, `upS_comp`).
-/

open CategoryTheory Limits Simplicial Opposite

universe u v

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.KanComplexUniverseLift

open _root_.SSet

variable {X : SSet.{u}}

/-- A simplex of `ulift X`, as a map, gives a simplex of `X`. -/
def dnS {n : SimplexCategory} (f : (SSet.stdSimplex.{max u v}.obj n : SSet.{max u v}) ⟶ SSet.uliftFunctor.{v, u}.obj X) :
    (SSet.stdSimplex.{u}.obj n : SSet.{u}) ⟶ X :=
  SSet.yonedaEquiv.symm (SSet.yonedaEquiv f).down

/-- A simplex of `X`, as a map, gives a simplex of `ulift X`. -/
def upS {n : SimplexCategory} (g : (SSet.stdSimplex.{u}.obj n : SSet.{u}) ⟶ X) :
    (SSet.stdSimplex.{max u v}.obj n : SSet.{max u v}) ⟶ SSet.uliftFunctor.{v, u}.obj X :=
  SSet.yonedaEquiv.symm (ULift.up (SSet.yonedaEquiv g) : (SSet.uliftFunctor.{v, u}.obj X).obj (op n))

lemma dnS_upS {n : SimplexCategory} (g : (SSet.stdSimplex.{u}.obj n : SSet.{u}) ⟶ X) : dnS.{u, v} (upS.{u, v} g) = g := by
  have h : SSet.yonedaEquiv (upS.{u, v} g) =
      (ULift.up (SSet.yonedaEquiv g) : (SSet.uliftFunctor.{v, u}.obj X).obj (op n)) :=
    Equiv.apply_symm_apply _ _
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (upS.{u, v} g)).down = g
  rw [h]
  exact Equiv.symm_apply_apply _ _

lemma upS_dnS {n : SimplexCategory}
    (f : (SSet.stdSimplex.{max u v}.obj n : SSet.{max u v}) ⟶ SSet.uliftFunctor.{v, u}.obj X) : upS.{u, v} (dnS.{u, v} f) = f := by
  have h : SSet.yonedaEquiv (dnS.{u, v} f) = (SSet.yonedaEquiv f).down := Equiv.apply_symm_apply _ _
  change SSet.yonedaEquiv.symm (ULift.up (SSet.yonedaEquiv (dnS.{u, v} f)) :
    (SSet.uliftFunctor.{v, u}.obj X).obj (op n)) = f
  rw [h]
  exact Equiv.symm_apply_apply _ _

lemma dnS_comp {m n : SimplexCategory} (φ : m ⟶ n)
    (f : (SSet.stdSimplex.{max u v}.obj n : SSet.{max u v}) ⟶ SSet.uliftFunctor.{v, u}.obj X) :
    dnS.{u, v} (SSet.stdSimplex.map φ ≫ f) = SSet.stdSimplex.map φ ≫ dnS.{u, v} f := by
  have e : SSet.stdSimplex.map φ ≫ f =
      SSet.yonedaEquiv.symm ((SSet.uliftFunctor.{v, u}.obj X).map φ.op (SSet.yonedaEquiv f)) := by
    rw [← SSet.yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply]
  rw [dnS, dnS, SSet.yonedaEquiv_symm_naturality_left, e, Equiv.apply_symm_apply]
  rfl

lemma upS_comp {m n : SimplexCategory} (φ : m ⟶ n) (g : (SSet.stdSimplex.{u}.obj n : SSet.{u}) ⟶ X) :
    upS.{u, v} (SSet.stdSimplex.map φ ≫ g) = SSet.stdSimplex.map φ ≫ upS.{u, v} g := by
  rw [← upS_dnS.{u, v} (SSet.stdSimplex.map φ ≫ upS.{u, v} g), dnS_comp, dnS_upS]

end StableAdams.GammaSpaceHomotopyTheory.KanComplexUniverseLift
