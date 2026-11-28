module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev RankChain (X : PtSSet.{1}) (k n : ℕ) :=
  ComposableArrows (simplexCategoryOf (selfEqRankSing X k)) n

/-- The actual ordinal diagram of a positive or zero rank subdivision
simplex, with no change of simplex category. -/
abbrev nativeMayRankOrdinalChain {X : PtSSet.{1}} {k n : ℕ} (c : RankChain X k n) :
    ComposableArrows SimplexCategoryᵒᵖ n :=
  c ⋙ ULiftHom.down ⋙ CategoryOfElements.π (selfEqRankSing X k)

/-- Read the first vertex of each term by its map back to the initial
simplex of the chain. -/
abbrev nativeMayRankFirstOperator {X : PtSSet.{1}} {k n : ℕ} (c : RankChain X k n) :
    ⦋n⦌ ⟶ (c.obj 0).objDown.1.unop :=
  IndexBar.β (nativeMayRankOrdinalChain c)

theorem nativeMayRankFirstOperator_apply {X : PtSSet.{1}} {k n : ℕ}
    (c : RankChain X k n) (i : Fin (n + 1)) :
    (nativeMayRankFirstOperator c).toOrderHom i =
      (c.map (homOfLE (Fin.zero_le i))).down.hom.unop.toOrderHom 0 := rfl

/-- The subdivision map uses precisely the indicated first vertices
in the given initial rank simplex. -/
theorem nativeMayRankFirstVertex_app {X : PtSSet.{1}} {k n : ℕ}
    (c : RankChain X k n) :
    (firstVertexMap (selfEqRankSing X k)).app (op ⦋n⦌) c =
      (selfEqRankSing X k).map (nativeMayRankFirstOperator c).op (c.obj 0).objDown.2 := rfl

open private simplexParameterMap from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic

/-- Every interval of the pure action on a subdivided simplex is the
geometric interval in its initial simplex restricted along the actual
first-vertex operator. -/
theorem nativeMayRankSubdivisionIntervalLabel {X : PtSSet.{1}} {k n : ℕ}
    (c : RankChain X k n) {i j : Fin (n + 1)} (f : i ⟶ j) :
    nativeMayRankIntervalLabel X ((firstVertexMap (selfEqRankSing X k)).app (op ⦋n⦌) c) f =
      (nativeMayRankIntervalLabel X (c.obj 0).objDown.2
        (homOfLE ((nativeMayRankFirstOperator c).toOrderHom.monotone (leOfHom f)))).comp
          (simplexParameterMap (nativeMayRankFirstOperator c)) :=
  nativeMayRankIntervalLabel_restriction X (nativeMayRankFirstOperator c) (c.obj 0).objDown.2 f

/-- The interval beginning at the first vertex is the paper's prefix
family in the same geometric rank simplex. -/
theorem nativeMayRankIntervalLabel_zero {X : PtSSet.{1}} {k n : ℕ}
    (s : (selfEqRankSing X k) _⦋n⦌) (j : Fin (n + 1)) :
    nativeMayRankIntervalLabel X s (homOfLE (Fin.zero_le j)) = selfEqRankFamily X k s j :=
  ContinuousMap.ext fun _ => rfl

private theorem intervalLabel_congr {X : PtSSet.{1}} {k n : ℕ}
    (s : (selfEqRankSing X k) _⦋n⦌) {a b a' b' : Fin (n + 1)}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
    nativeMayRankIntervalLabel X s (homOfLE h) = nativeMayRankIntervalLabel X s (homOfLE h') := by
  subst a' b'
  rfl

end StableAdams.EvenPicardSpectrum.MayRectification
