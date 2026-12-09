module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.OperatorBarMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strict prefix labels of a chain of simplices

Kitchloo, proof of Theorem 5.12. For a composable chain `c` of simplices of the rank-`k` singular
nerve `selfEqRankSing X k`, `nativeMayRankChainArrow` is the ordinal arrow between two simplices of
the chain and `nativeMayRankStrictPrefix` is the strict prefix label from `a` to `b`: the rank-`k`
family of the simplex at `a`, read at the initial vertex of the simplex at `b`. The ordinal arrows
compose along the chain (`nativeMayRankChainArrow_comp`), and the simplex at `i` restricts along
the arrow to the simplex at `j` (`nativeMayRankChainArrow_restrict`).
-/

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1}) (k : ℕ) {n : ℕ}
  (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X k)) n)

/-- The ordinal arrow of a chain between two of its simplices. -/
abbrev nativeMayRankChainArrow {a b : Fin (n+1)} (h : a ≤ b) :
    (c.obj b).objDown.1.unop ⟶ (c.obj a).objDown.1.unop :=
  (c.map (homOfLE h)).down.hom.unop

/-- The strict prefix label from `a` to `b`: the rank-`k` family of the simplex at `a`, read at the
initial vertex of the later simplex. -/
abbrev nativeMayRankStrictPrefix {a b : Fin (n+1)} (h : a ≤ b) :=
  selfEqRankFamily X k (c.obj a).objDown.2 ((nativeMayRankChainArrow X k c h).toOrderHom 0)

theorem nativeMayRankChainArrow_comp {i j l : Fin (n+1)} (hij : i ≤ j) (hjl : j ≤ l) :
    nativeMayRankChainArrow X k c (hij.trans hjl) =
      nativeMayRankChainArrow X k c hjl ≫ nativeMayRankChainArrow X k c hij := by
  unfold nativeMayRankChainArrow
  rw [show homOfLE (hij.trans hjl) = homOfLE hij ≫ homOfLE hjl from rfl, c.map_comp]
  rfl

theorem nativeMayRankChainArrow_restrict {i j : Fin (n+1)} (hij : i ≤ j) :
    (selfEqRankSing X k).map (nativeMayRankChainArrow X k c hij).op (c.obj i).objDown.2 =
      (c.obj j).objDown.2 :=
  (c.map (homOfLE hij)).down.map_val

end StableAdams.EvenPicardSpectrum.MayRectification
