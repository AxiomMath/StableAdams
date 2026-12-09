module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.SourceInterval
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.FirstVertex

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification

namespace StableAdams.EvenPicardSpectrum.MayRectification

open private intervalLabel_congr from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.FirstVertex

/-- An interval whose earlier cutoff is the initial vertex is the strict prefix. -/
theorem nativeMayRankSourceInterval_from_self (X : PtSSet.{1}) (k : ℕ) {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X k)) n)
    {a r : Fin (n + 1)} (har : a ≤ r) :
    nativeMayRankSourceInterval X k c (le_refl a) har = nativeMayRankStrictPrefix X k c har := by
  have identity : nativeMayRankChainArrow X k c (le_refl a) = 𝟙 _ := by
    unfold nativeMayRankChainArrow
    rw [show homOfLE (le_refl a) = 𝟙 a from rfl, c.map_id]
    rfl
  have start : (nativeMayRankChainArrow X k c (le_refl a)).toOrderHom 0 = 0 :=
    congrArg (fun f : (c.obj a).objDown.1.unop ⟶ _ => f.toOrderHom 0) identity
  let stop := (nativeMayRankChainArrow X k c har).toOrderHom 0
  change nativeMayRankIntervalLabel X _ (homOfLE _) = _
  exact (intervalLabel_congr (c.obj a).objDown.2 start (rfl : stop = stop) _
    (Fin.zero_le stop)).trans (nativeMayRankIntervalLabel_zero (c.obj a).objDown.2 stop)

end StableAdams.EvenPicardSpectrum.MayRectification
