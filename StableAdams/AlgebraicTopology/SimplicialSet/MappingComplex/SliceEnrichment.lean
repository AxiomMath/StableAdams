module

public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.FunctionComplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite supports and postcomposition on mapping objects

A finite support in a simplicial set `X` is a finite collection of simplices of `X` (`FinSupp`).
`postMap K g : A^K ⟶ A'^K` is postcomposition with `g : A ⟶ A'` on the mapping objects
`mapObj K`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace SliceEnrich

open SSet FunComplex

variable {B : Type u} [SmallCategory B]

/-! ### Finite supports -/

/-- A finite support in `X`: a finite collection of simplices. -/
abbrev FinSupp (X : SSet.{u}) := Finset (Σ n : ℕ, X _⦋n⦌)

/-! ### Postcomposition -/

variable {S E F : SSet.{u}} (p : E ⟶ S) (q : F ⟶ S)

/-- Postcomposition `A^K → B^K`. -/
def postMap (K : SSet.{u}) {A A' : SSet.{u}} (g : A ⟶ A') : mapObj K A ⟶ mapObj K A' where
  app U := ↾fun (f : K ⊗ SSet.stdSimplex.obj U.unop ⟶ A) => f ≫ g
  naturality U V θ := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    let f' : K ⊗ SSet.stdSimplex.obj U.unop ⟶ A := f
    change (K ◁ SSet.stdSimplex.map θ.unop) ≫ f' ≫ g = ((K ◁ SSet.stdSimplex.map θ.unop) ≫ f') ≫ g
    rw [Category.assoc]

end SliceEnrich

end StableAdams.SectionedFibrationClassification
