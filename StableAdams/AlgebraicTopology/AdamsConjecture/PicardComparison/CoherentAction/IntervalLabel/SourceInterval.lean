module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.Prefix
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.FirstVertex
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.FamilyNaturality

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (X : PtSSet.{1}) (k : ℕ) {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X k)) n)

private theorem ordered {a r s : Fin (n+1)} (har : a ≤ r) (hrs : r ≤ s) :
    (nativeMayRankChainArrow X k c har).toOrderHom 0 ≤
      (nativeMayRankChainArrow X k c (har.trans hrs)).toOrderHom 0 := by
  rw [nativeMayRankChainArrow_comp X k c har hrs]
  exact (nativeMayRankChainArrow X k c har).toOrderHom.monotone (Fin.zero_le _)

/-- The interval from the old cutoff to the new one in the original source simplex. -/
def nativeMayRankSourceInterval {a r s : Fin (n+1)} (har : a ≤ r) (hrs : r ≤ s) :=
  nativeMayRankIntervalLabel X (c.obj a).objDown.2 (homOfLE (ordered X k c har hrs))

open private intervalLabel_comp from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic

theorem nativeMayRankSourceInterval_reindex {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    {a r s : Fin (m+1)} (har : a ≤ r) (hrs : r ≤ s) :
    nativeMayRankSourceInterval X k ((SimplexCategory.toCat.map α).toFunctor ⋙ c) har hrs =
      nativeMayRankSourceInterval X k c (α.toOrderHom.monotone har) (α.toOrderHom.monotone hrs) := rfl

open private intervalLabel_congr from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.FirstVertex

/-- Changing the initial simplex pulls back the whole intervening label,
even when neither endpoint of the interval is the new initial vertex. -/
theorem nativeMayRankSourceInterval_changeSource {a b r s : Fin (n+1)}
    (hab : a ≤ b) (hbr : b ≤ r) (hrs : r ≤ s) :
    (nativeMayRankSourceInterval X k c (hab.trans hbr) hrs).comp
      (simplexParameterMap (nativeMayRankChainArrow X k c hab)) =
      nativeMayRankSourceInterval X k c hbr hrs := by
  let θ := nativeMayRankChainArrow X k c hab
  have endpoints {j : Fin (n+1)} (hbj : b ≤ j) :
      θ.toOrderHom ((nativeMayRankChainArrow X k c hbj).toOrderHom 0) =
      (nativeMayRankChainArrow X k c (hab.trans hbj)).toOrderHom 0 := by
    rw [nativeMayRankChainArrow_comp X k c hab hbj]
    rfl
  let h := ordered X k c hbr hrs
  have e := nativeMayRankIntervalLabel_restriction X θ (c.obj a).objDown.2 (homOfLE h)
  have h' := intervalLabel_congr (c.obj a).objDown.2 (endpoints hbr) (endpoints (hbr.trans hrs))
    (θ.toOrderHom.monotone h) (ordered X k c (hab.trans hbr) hrs)
  refine (congrArg (fun g => g.comp (simplexParameterMap θ)) h'.symm).trans ?_
  rw [nativeMayRankChainArrow_restrict X k c hab] at e
  exact e.symm

end StableAdams.EvenPicardSpectrum.MayRectification
