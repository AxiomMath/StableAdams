module

public import StableAdams.AlgebraicTopology.Localization.Rationalization.PiTwoTorsionFree
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Basic
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.GLCollapseSquare
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorFiber
import StableAdams.AlgebraicTopology.Localization.Rationalization.FiberSequence
import StableAdams.AlgebraicTopology.Localization.Rationalization.UnitHomotopy
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ArithmeticFractureSquare.Serre
open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.SerreLocal StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder

noncomputable section
namespace StableAdams.RankOneFiberDegree

theorem rationalGLSection_sc_piTwoTorsionFree (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (n : ℕ) (J : Vec n) (S : RS n) :
    let Z := rationalSourceRealization.obj (SR.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n J).obj S))
    SimplyConnectedSpace Z ∧ PiTwoTorsionFree Z := by
  let L := (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n J).obj S)
  let y : L _⦋0⦌ := ((tauTop eT eT n J).app S).app _ (topENVtx eT n J S)
  let Y := SSet.toTop.obj L
  have hY : SimplyConnectedSpace Y := (sc_fin_sec_any eT J S ⟨y⟩).1
  let K := SR.obj L
  let x := (sSetTopAdj.unit.app L).app _ y
  let _ : SimplyConnectedSpace (SSet.toTop.obj K) := sc_sing Y
  have h01 := pi01_of_sc K
  let Q := rationalRealization.obj K
  let _ : SimplyConnectedSpace Q := (sc_sing_ratSing ⟨Y, BKCompleteness.realPt L y⟩).2
  let base := aU K (BKCompleteness.realPt K x)
  have hl := (isLocalMul_iff SQ _).mp (isLocalMul_rationalCompletion K x h01.1 h01.2 0)
  have hQ : PiTwoTorsionFree Q := by
    intro z s hs v hv
    let e := (basepointChangeMulEquiv (PathConnectedSpace.somePath z base) 2).toAdditive
    apply e.injective
    rw [map_zero]
    have he : s • e v = 0 := by rw [← map_zsmul, hv, map_zero]
    rcases lt_or_gt_of_ne hs with h | h
    · apply (hl (-s) (show 0 < -s by omega)).injective
      simp [he]
    · apply (hl s h).injective
      simpa only [smul_zero] using he
  exact ⟨sc_sing Q, piTwoTorsionFree_of_weq_rev (sSetTopAdj.counit.app Q).hom
    (SingularCounitTriad.isCubicalWeakEquivalence_counit Q) hQ⟩

end StableAdams.RankOneFiberDegree
