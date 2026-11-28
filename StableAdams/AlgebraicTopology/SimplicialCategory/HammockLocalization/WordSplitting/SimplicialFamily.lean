module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.RelativeFunctor
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Simplicial operators on the hammocks of a strict simplicial family

For the strict simplicial family of degreewise relative categories `(C_q, W_q)` of a
simplicial category `C` with marked arrows `W` (`DegreewiseHammockComparison.Hammock.Deg`, `Wq`;
the simplicial operators `θ^* = opF θ` are relative functors, identity on objects, strictly
functorial), `hamOp θ : Z_w(C_q, W_q; x, y) ⥤ Z_w(C_p, W_p; x, y)` is the functor of hammocks
induced by `θ^*`; `hamMap_congr` transports `hamMap` along equalities of relative functors.
-/

open CategoryTheory Opposite

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.HamFamily

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd
 StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.HamRel
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (W : MorphismProperty C)
  [W.IsMultiplicative]

/-- `hamMap` respects equality of relative functors (heterogeneously). -/
lemma hamMap_congr {D E : Type*} [Category D] [Category E] {V : MorphismProperty D}
    {V' : MorphismProperty E} [V.IsMultiplicative] [V'.IsMultiplicative] {F G : D ⥤ E}
    (hF : V ≤ V'.inverseImage F) (hG : V ≤ V'.inverseImage G) (h : F = G) (w : SWord) (x y : D) :
    HEq (hamMap F hF w x y) (hamMap G hG w x y) := by
  subst h; rfl

/-- **The simplicial operator** `θ^* : Z_w(C_q, W_q; x, y) ⥤ Z_w(C_p, W_p; x, y)`. -/
abbrev hamOp {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (w : SWord) (X Y : C) :
    Ham (Wq W q) w (toDeg q X) (toDeg q Y) ⥤ Ham (Wq W p) w (toDeg p X) (toDeg p Y) :=
  hamMap (opF θ) (opF_rel W θ) w (toDeg q X) (toDeg q Y)

variable (s t : SWord) (hs : 0 < s.n) (ht : 0 < t.n) (X Y : C)

end StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.HamFamily
