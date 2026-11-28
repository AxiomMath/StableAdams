module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.DeloopingSquare
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The replaced path fibration over `∇(B)₁`

* `DtMap`, `Gmap`: the constructions `Dt` and `G` on maps of Γ-spaces;
* `pathRep B`: the replaced path fibration `Z_B → G_B(S¹)` (the functorial row fibration replacement
  of `proj B 0`), with its diagonal `qB`;
* `subsingleton_diag_circle_zero`: `∇(B)₁ = diag G_B(S¹)` has a single vertex.
-/

noncomputable section

open CategoryTheory Limits Simplicial HomotopicalAlgebra

universe u

/-! ### The Γ-space form -/

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.PathFib

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
 StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.SegalPath StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.SegalDeloop
  StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

attribute [local instance] KanQuillen.modelCategory

variable {A B : GammaSpace.{u}}

/-- `Dt` on Γ-maps: `A(X ∧ Sⁿ) → B(X ∧ Sⁿ)` on diagonals. -/
def DtMap (φ : A ⟶ B) (n : ℕ) : Dt A n ⟶ Dt B n :=
  Functor.whiskerRight (Functor.whiskerRight (Functor.whiskerLeft (Functor.curry.obj FinPt.smash ⋙
    (Functor.whiskeringLeft _ _ _).obj (sphere n)) ((Functor.whiskeringRight _ _ _).map φ.hom))
    (diagonalFunctor Pointed)) PtSSet.toSSet

/-- `G` on Γ-maps. -/
def Gmap (X : SimplicialObject FinPt) (φ : A ⟶ B) (n : ℕ) : G A n X ⟶ G B n X :=
  Functor.whiskerLeft X (DtMap φ n)

variable (B)

/-- The replaced path fibration `Z_B → G_B(S¹)` (functorial row fibration replacement of `proj`). -/
abbrev pathRep := MappingComplexComponents.rowFact (proj B 0)

/-- Its diagonal. -/
abbrev qB : diag.obj (pathRep B).Z ⟶ diag.obj (G B 0 circle) := diag.map (pathRep B).p

variable {B}

variable (B)

/-- `∇(B)₁ = diag G_B(S¹)` has a single vertex. -/
instance subsingleton_diag_circle_zero : Subsingleton ((diag.obj (G B 0 circle)) _⦋0⦌) :=
  subsingleton_Dt_of_n_eq_zero B 0 (circle.obj (Opposite.op ⦋0⦌)) rfl (Opposite.op ⦋0⦌)

variable {B}

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.PathFib
