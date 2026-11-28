module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.NaturalityLowering
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized raising and lowering maps of the `(𝒟, GL)` rigid action nerves

`raiseΦ`, `lowerΦ`: the realizations of the nerves of `realRaise` (for `S ⊆ T`) and of `realLower`
(for `T ⊆ S`), as continuous maps from `Q (glNerve n I S)` to `Q (glNerve n I T)`.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType AnalyticMiddle StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

variable {n : ℕ} (I : Vec n)

set_option maxHeartbeats 4000000 in
/-- The realization of the nerve of the realized rigid inclusion. -/
def raiseΦ {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    C(StableAdams.SimplicialSpaceRealization.Q (glNerve n I S), StableAdams.SimplicialSpaceRealization.Q (glNerve n I T)) :=
  StableAdams.SimplicialSpaceRealization.map
    (realRaise dglBlock dglGroupConds (vecI I) (fun _ _ => realizedDGL_vui _) realizedDGL_pointedLabels
      (whY_realizedDGL n _) (whM_realizedDGL n _) (nz_mono h)).nerveMap

set_option maxHeartbeats 4000000 in
/-- The realization of the nerve of the realized lowering. -/
def lowerΦ {S T : RS n} (_h : T.carrier ⊆ S.carrier) :
    C(StableAdams.SimplicialSpaceRealization.Q (glNerve n I S), StableAdams.SimplicialSpaceRealization.Q (glNerve n I T)) :=
  StableAdams.SimplicialSpaceRealization.map
    (realLower dglBlock dglGroupConds (vecI I) (fun _ _ => realizedDGL_vui _) realizedDGL_pointedLabels
      (whY_realizedDGL n _) (whM_realizedDGL n _) (nz T.carrier) (nz S.carrier)).nerveMap

end StableAdams.ArithmeticFractureSquare.ModP.Et
