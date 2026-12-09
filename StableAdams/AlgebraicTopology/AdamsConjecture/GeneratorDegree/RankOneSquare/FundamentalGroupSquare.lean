module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrowHomotopy
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option quotPrecheck false

open private unaryAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

private abbrev originalRoute :=
  (placOriginalOrbitOmegaToEvenPicard p q hpq).comp
    ((placMarkedLocalizedRankOneToOriginalOrbitOmega p q).comp
      (placCorrectedRankOneUnaryToOriginalLocalizedTorus p q hpq))

private abbrev sphereBarRoute :=
  ((SSet.toTop.map (placRankOneSphereBarMayToEvenPicard p)).hom.comp
    (SSet.toTop.map (placCorrectedRankOneUnaryToSphereBar p q hpq)).hom).comp
    (placCorrectedRankOneUnaryIntervalTorusMap p q hpq)

/-- The whole rank-one square with the actual original κQ upper map,
followed by the realized stable classifier. -/
def placCorrectedRankOneTorusOriginalOrbitSquare_homotopy :
    (originalRoute p q hpq).Homotopy (sphereBarRoute p q hpq) :=
  let h := (ContinuousMap.Homotopy.refl (placOriginalOrbitOmegaToEvenPicard p q hpq)).comp
    (placCorrectedRankOneTorusUpperOrbit_homotopy p q hpq).some
  let k := (placCorrectedRankOneUnaryMaySquare_homotopy p q hpq).comp
    (ContinuousMap.Homotopy.refl (placCorrectedRankOneUnaryIntervalTorusMap p q hpq))
  h.trans k

/-- The actual square commutes on ordinary based loops with the
basepoint path specified by the whole-map homotopy. -/
theorem placCorrectedRankOneTorusOriginalOrbitSquare_onPiOne (z : Torus (unaryAdams p q hpq))
    (l : FundamentalGroup (Torus (unaryAdams p q hpq)) z) :
    let h := placCorrectedRankOneTorusOriginalOrbitSquare_homotopy p q hpq
    FundamentalGroup.fundamentalGroupMulEquivOfPath (h.evalAt z)
      (FundamentalGroup.map (originalRoute p q hpq) z l) =
      FundamentalGroup.map (sphereBarRoute p q hpq) z l :=
  (placCorrectedRankOneTorusOriginalOrbitSquare_homotopy p q hpq).fundamentalGroupMulEquivOfPath_evalAt_map z l

end StableAdams.PLocalStableAdamsConjecture
