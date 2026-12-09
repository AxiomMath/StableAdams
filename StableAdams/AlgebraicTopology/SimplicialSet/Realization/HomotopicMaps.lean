module

import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SimplicialHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

private theorem realized_homotopy {X Y : SSet.{1}} {u v : X ⟶ Y} (h : SSet.Homotopy u v) :
    (SSet.toTop.map u).hom.Homotopic (SSet.toTop.map v).hom :=
  ⟨StableAdams.EvenPicardSpectrum.MayRectification.realizedPrism h.h h.h₀ h.h₁
    StableAdams.EvenPicardSpectrum.MayRectification.realizedPrismInterval⟩

end StableAdams.PLocalStableAdamsConjecture
