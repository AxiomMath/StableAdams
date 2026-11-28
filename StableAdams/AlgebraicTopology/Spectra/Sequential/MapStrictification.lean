module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Degreewise
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed simplicial homotopies and chains of them

For pointed simplicial sets `X`, `Y`:

* `PtSHom`: pointed simplicial homotopies (constant at the basepoint) between maps of the underlying
  simplicial sets;
* `PtChain`: finite chains of pointed homotopies between pointed maps.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial SSet StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SpecRect

/-! ### Pointed homotopies -/

section Pointed

variable {X Y W : PtSSet.{u}}

/-- A pointed simplicial homotopy from `a` to `b` (constant at the basepoint). -/
def PtSHom (a b : PtSSet.toSSet.obj X ⟶ PtSSet.toSSet.obj Y) : Prop :=
  ∃ H : PtSSet.toSSet.obj X ⊗ Δ[1] ⟶ PtSSet.toSSet.obj Y, ι₀ ≫ H = a ∧ ι₁ ≫ H = b ∧
    ∀ (K : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj K),
      H.app K (((X.obj K).point : (PtSSet.toSSet.obj X).obj K), t) = (Y.obj K).point

end Pointed

/-! ### Chains of pointed homotopies between pointed maps -/

section Chains

variable {X Y W : PtSSet.{u}}

/-- Finite chains of pointed homotopies between pointed maps. -/
def PtChain (f g : X ⟶ Y) : Prop :=
  Relation.ReflTransGen (fun a b : X ⟶ Y => PtSHom (PtSSet.toSSet.map a) (PtSSet.toSSet.map b)) f g

end Chains

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SpecRect
