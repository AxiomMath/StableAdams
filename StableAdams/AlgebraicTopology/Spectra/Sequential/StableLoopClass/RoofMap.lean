module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.HomotopyCategoryMap
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

abbrev realizedZero (E : Spectrum.{1}) := SSet.toTop.obj (toSSet.obj (E.E 0))

abbrev roofMap {D E F : Spectrum.{1}} (left : D ⟶ E) (right : D ⟶ F)
    (hl : IsStableWeakEquivalence left) :=
  (Localization.isoOfHom stableQ RelativeCategoryHammocks.stableWeakEquivalences left hl).inv ≫ stableQ.map right

end StableAdams.PLocalStableAdamsConjecture
