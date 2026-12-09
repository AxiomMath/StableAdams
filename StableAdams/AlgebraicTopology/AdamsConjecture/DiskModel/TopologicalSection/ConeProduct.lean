module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.NaturalityModelMaps
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The model map `τ̃ : (𝒟¹, N) → (𝒟, GL)` on realized rigid action nerves

`tauΦ I S`: `Q` of the nerve of the realized model functor `realHomS τ̃` of rigid action categories
(labels through `N_J → GL_J`), a continuous map from `Q (enNerve n I S)` to `Q (glNerve n I S)`.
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
/-- `Q` of the nerve of the realized model functor of `τ̃`. -/
def tauΦ (S : RS n) : C(StableAdams.SimplicialSpaceRealization.Q (enNerve n I S), StableAdams.SimplicialSpaceRealization.Q (glNerve n I S)) :=
  StableAdams.SimplicialSpaceRealization.map (realHomS (sphereTauHom SpecC) enBlock dglBlock enGroupConds dglGroupConds (I := vecI I)
    (fun _ _ => realizedEN_vui _) (fun _ _ => realizedDGL_vui _) realizedEN_pointedLabels realizedDGL_pointedLabels
    (whY_realizedEN n _) (whM_realizedEN n _) (whY_realizedDGL n _) (whM_realizedDGL n _) (up (nz S.carrier))).nerveMap

end StableAdams.ArithmeticFractureSquare.ModP.Et
