module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The replacement arrows on mapping complexes

Let `M` be a simplicial model category with data `D`, with the replacement arrows `q : Q → 1`,
`j : 1 → R` of `D.factCof`, `D.factTrivCof` and `C = R Q`. Pre- and postcomposition with these
arrows on the mapping complexes of `M` give the maps

`Map(X, Y) --q_X^*--> Map(Q X, Y) --(j_Y)_*--> Map(Q X, R Y)`,
`Map(Q X, R Y) <--(j_{QX})^*-- Map(C X, R Y) <--(R q_Y)_*-- Map(C X, C Y)`:

the forward leg `fwdL D X Y` and the two backward arrows `bwd1 D X Y`, `bwd2 D X Y`. No simplicial
enrichment of `Q`, `R`, `C` is used.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite SimplicialCategory
  HomotopicalAlgebra MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BifibrantLocalizationComparison

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex

section Data

variable {M : Type (u + 1)} [Category.{u} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M)

/-! ### The original replacement arrows -/

/-- `Q X`. -/
abbrev QX (X : M) : M := (Q D.factCof).obj X
/-- `R Y`. -/
abbrev RX (Y : M) : M := (R D.factTrivCof).obj Y
/-- `C X = R Q X`. -/
abbrev CX (X : M) : M := RX D (QX D X)
/-- `q_X : Q X ⟶ X`. -/
abbrev qX (X : M) : QX D X ⟶ X := q D.factCof X
/-- `j_Y : Y ⟶ R Y`. -/
abbrev jX (Y : M) : Y ⟶ RX D Y := j D.factTrivCof Y
/-- `j_{QX} : Q X ⟶ C X`. -/
abbrev jQ (X : M) : QX D X ⟶ CX D X := j D.factTrivCof (QX D X)
/-- `R q_Y : C Y ⟶ R Y`. -/
abbrev rq (Y : M) : CX D Y ⟶ RX D Y := (R D.factTrivCof).map (qX D Y)

/-- `(j_{QX})^* : Map(C X, R Y) ⟶ Map(Q X, R Y)` (weak). -/
abbrev bwd1 (X Y : M) : sHom (CX D X) (RX D Y) ⟶ sHom (QX D X) (RX D Y) :=
  ((sHomFunctor M).map (jQ D X).op).app (RX D Y)
/-- `(R q_Y)_* : Map(C X, C Y) ⟶ Map(C X, R Y)` (weak). -/
abbrev bwd2 (X Y : M) : sHom (CX D X) (CX D Y) ⟶ sHom (CX D X) (RX D Y) :=
  ((sHomFunctor M).obj (op (CX D X))).map (rq D Y)

/-- The forward leg `Map(X, Y) --q_X^*--> Map(Q X, Y) --(j_Y)_*--> Map(Q X, R Y)`. -/
abbrev fwdL (X Y : M) : sHom X Y ⟶ sHom (QX D X) (RX D Y) :=
  ((sHomFunctor M).map (qX D X).op).app Y ≫ ((sHomFunctor M).obj (op (QX D X))).map (jX D Y)

variable [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]

end Data

end StableAdams.GammaSpaceHomotopyTheory.BifibrantLocalizationComparison
