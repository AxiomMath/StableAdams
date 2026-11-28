module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.RationalFiberNormalizerRow
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.LocalizationFiberComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.RationalGLSectionPiTwo
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.RationalHomologyEquiv
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.RationalSimplyConnected
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational analytic fibre and the actual GL row

The analytic and normalizer comparisons take place after rationalization.
The simply connected GL row supplies simple connectivity at the rational
anchors in every grade.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace StableAdams.RankOneFiberDegree

variable (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
  (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))
  (n : ℕ) (J : Vec n) (S : RS n)

include eT₃ in
private theorem enRationalSection_simplyConnected :
    SimplyConnectedSpace (rationalSourceRealization.obj
      (((rowEN (singularAnalyticRealization (𝟭 SSet.{0})) eT₁).X.sec n J).obj S)) := by
  let _ := (rationalGLSection_sc_piTwoTorsionFree eT₃ n J S).1
  exact sc_of_weq_rev
    (rationalKanSectionMap (rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃) n J S).hom
    (rationalKanTauTop_weak eT₁ eT₃ n J S)

include eT₁ eT₃ hzT in
private theorem snRationalSection_simplyConnected :
    SimplyConnectedSpace (rationalSourceRealization.obj
      (((rowS (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n J).obj S)) := by
  let f := (StableAdams.ArithmeticFractureSquare.RigidReedyU.secNat (rigZ (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT) n J).app S
  exact (rationalSourceRealization_sc_iff_of_weak f (isEquiv_rigZ hzT eT₁ eT n J S)).mp
    (enRationalSection_simplyConnected eT₁ eT₃ n J S)

include e0 eT eT₁ eT₃ hzT in
/-- The actual analytic rational-source section is simply connected in
every grade. -/
theorem analyticRationalSection_simplyConnected :
    SimplyConnectedSpace (rationalSourceRealization.obj ((rigSObjAnU.X.sec n J).obj S)) := by
  let f := (StableAdams.ArithmeticFractureSquare.RigidReedyU.secNat (anToRealU e0 eT) n J).app S
  exact (rationalSourceRealization_sc_iff_of_weak f (isEquiv_anToRealU_SN e0 eT n J S)).mpr
    (snRationalSection_simplyConnected eT eT₁ eT₃ hzT n J S)

/-- The fibre homology comparison through the actual analytic, straightened
normalizer, and rational GL rows. -/
def analyticTopGLRationalFibreIso (R : Type 1) [CommRing R] (k : ℕ)
    (zA : rationalSourceRealization.obj ((rigSObjAnU.X.sec n J).obj (zeroRS n)))
    (zS : rationalSourceRealization.obj
      (((rowS (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n J).obj (zeroRS n)))
    (zEN : rationalSourceRealization.obj
      (((rowEN (singularAnalyticRealization (𝟭 SSet.{0})) eT₁).X.sec n J).obj (zeroRS n)))
    (w : rationalSourceRealization.obj
      (SR.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃).X.sec n J).obj (zeroRS n)))) :
    homotopyFibreHomology R k (rationalSourceProjection rigSObjAnU n J S).hom zA ≅
      homotopyFibreHomology R k
        (plRationalSourceProjection (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃) n J S).hom w := by
  let _ := (rationalGLSection_sc_piTwoTorsionFree eT₃ n J (zeroRS n)).1
  let _ := snRationalSection_simplyConnected eT eT₁ eT₃ hzT n J (zeroRS n)
  let f := rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃
  let M := anchoredTopFibreMap R k (rationalKanSectionMap f n J S)
    (rationalKanSectionMap f n J (zeroRS n)) (rationalKanSectionMap_projection f n J S) zEN w
  have : IsIso M := anchoredTopFibreMap_isIso R k _ _ _ zEN w
    (rationalKanTauTop_weak eT₁ eT₃ n J S) (rationalKanTauTop_weak eT₁ eT₃ n J (zeroRS n))
  exact analyticRowRationalFibreIso R k e0 eT eT₁ hzT n J S zA zS zEN ≪≫ asIso M

end StableAdams.RankOneFiberDegree
