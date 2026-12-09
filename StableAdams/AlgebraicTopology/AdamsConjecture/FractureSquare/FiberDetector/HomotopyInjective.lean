module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizedLegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.GLCollapseSquare
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.LocalizationHomotopyInjective
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.HomotopyInjectiveOfLocalization
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.CechBasePoint
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.EtaleHomotopyType.Straighten StableAdams.EtaleHomotopyType StableAdams.AlgebraicPermutativeCategories
open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section
namespace StableAdams.RankOneFiberDegree

/-- The ordinary GL section at the terminal topological mark. -/
abbrev markedGLSection (n : ℕ) (J : Vec n) (S : RS n) :=
  ((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) analyticBaseVertex).X.sec n J).obj S

/-- At the project's marks, the rational fracture leg detects all homotopy
classes in a degree where the integral GL section has torsion-free homotopy. -/
theorem markedAFSSectionPi_injective (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (k n : ℕ) (J : Vec n) (S : RS n)
    (x : (SR.obj (markedGLSection n J S)) _⦋0⦌)
    (htf : ∀ s : ℤ, s ≠ 0 → ∀ v : Additive (HomotopyGroup (Fin (k+2))
      (SSet.toTop.obj (SR.obj (markedGLSection n J S))) (StableAdams.ArithmeticFractureSquare.BKCompleteness.realPt _ x)), s • v = 0 → v = 0) :
    ∀ z, Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k+2))
      (realizedAFSRationalProjection (AdamsTop.kapAn p (wittComplexEmbedding q) (completedPointBaseVertex p)
        (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)) n J S).hom (x := z) rfl) := by
  apply selectedAFSSectionPi_injective p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p)
    (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (canonicalPaperPoint p) (markH p) (markH p)
    (markH p) (markL p) (markL p) (markL p) (markR p) (markR p) (markR p) mark0 analyticBaseVertex
    (zWeak_actual p) (alphaWeak_SN_actual p) (alphaWeak_EN_actual p) (alphaWeak_DGL_actual p)
    hpq (HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p)) analyticBaseVertex analyticBaseVertex zWeak_singularAnalyticRealization_id
  let Y := SSet.toTop.obj (markedGLSection n J S)
  have hX := SerreLocal.sc_fin_sec_any analyticBaseVertex J S
    ⟨((tauTop analyticBaseVertex analyticBaseVertex n J).app S).app _ (topENVtx analyticBaseVertex n J S)⟩
  let _ : SimplyConnectedSpace Y := hX.1
  let _ := PlTop.sc_sing Y
  have h01 := PlTop.pi01_of_sc (TopCat.toSSet.obj Y)
  exact realizedPLRationalProjection_pi_injective_at p _ n J S x h01.1 h01.2
    (PlTop.fgπ_sing Y hX.2 x) k htf

end StableAdams.RankOneFiberDegree
