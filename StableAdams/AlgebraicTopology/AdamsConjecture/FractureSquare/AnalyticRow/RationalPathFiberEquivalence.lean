module

import all StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.PathFiberHomology
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.GLComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.UncompletedAnalyticSource
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.LocalizedGLOfSimplyConnected
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.LocalizationRationalFiber
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.FiberHomologyMonoInvariance

@[expose] public section

/-!
# Actual topological comparisons of rational path fibres

Keep the weak equivalences of the rational fibre comparison and the
continuation over joined anchors, for use with integral homotopy.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.BKCompleteness
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

universe u

namespace StableAdams.RankOneFiberDegree

private theorem anchoredTopFibre_topWE {A B C D : TopCat.{u}} {f : A ⟶ B} {g : C ⟶ D}
    (a : A ⟶ C) (c : B ⟶ D) (sq : a ≫ g = f ≫ c)
    (ha : IsCubicalWeakEquivalence a.hom) (hc : IsCubicalWeakEquivalence c.hom)
    [PathConnectedSpace D] (b : B) (d : D) :
    TopWE (TopCat.of (fiber (endpointMap f.hom) b)) (TopCat.of (fiber (endpointMap g.hom) d)) :=
  (TopWE.of_weq _ (homotopyFibreSquareMap_weak a.hom c.hom (congrArg TopCat.Hom.hom sq) ha hc b)).trans
    (topWE_fiber_of_joined g.hom (PathConnectedSpace.joined (c b) d))

open private rationalizedStrictFibreInclusion_weak from StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.PathFiberHomology

/-- The path fibre of the rational source projection is weakly equivalent
to the rational source realization of the original path fibre. -/
theorem rationalPathFibre_topWE {E B : TopCat.{u}} (p : E ⟶ B) (b : B)
    [SimplyConnectedSpace E] [SimplyConnectedSpace B]
    [SimplyConnectedSpace (fiber (endpointMap p.hom) b)]
    (w : rationalSourceRealization.obj (TopCat.toSSet.obj B)) :
    TopWE
      (rationalSourceRealization.obj (TopCat.toSSet.obj (TopCat.of (fiber (endpointMap p.hom) b))))
      (TopCat.of (fiber (endpointMap (rationalSourceRealization.map (TopCat.toSSet.map p)).hom) w)) := by
  let q := TopCat.ofHom (endpointMap p.hom)
  let c := TopCat.ofHom (mappingPathConst p.hom)
  let C := rationalSourceRealization.map (TopCat.toSSet.map c)
  let _ : SimplyConnectedSpace (fiberTop q b) :=
    inferInstanceAs (SimplyConnectedSpace (fiber (endpointMap p.hom) b))
  let _ : SimplyConnectedSpace (mappingPath p.hom) :=
    sc_of_weq_rev (mappingPathPr p.hom) (isCubicalWeakEquivalence_mappingPathPr _)
  let _ : SimplyConnectedSpace (rationalRealization.obj (TopCat.toSSet.obj B)) :=
    (sc_sing_ratSing ⟨B, b⟩).2
  let _ : SimplyConnectedSpace (rationalSourceRealization.obj (TopCat.toSSet.obj B)) :=
    sc_sing (rationalRealization.obj (TopCat.toSSet.obj B))
  let bR := rationalSourcePoint _ (strictFibreSingularBase b)
  have hs : C ≫ rationalSourceRealization.map (TopCat.toSSet.map q) =
      rationalSourceRealization.map (TopCat.toSSet.map p) ≫ 𝟙 _ := by
    rw [Category.comp_id, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hw : IsCubicalWeakEquivalence C.hom := rationalSourceRealization_weak _
    (isWeakEquivalence_toSSet_map c
      (SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
        (isCubicalWeakEquivalence_mappingPathConst p.hom)))
  have H := anchoredTopFibre_topWE C (𝟙 _) hs hw (isCubicalWeakEquivalence_id _) w bR
  exact (TopWE.of_weq _ (rationalizedStrictFibreInclusion_weak q b
    (isSerreFibration_endpointMap p.hom))).trans H.symm

private theorem rationalSourceTopWE {X Y : TopCat.{u}} (h : TopWE X Y) :
    TopWE (rationalSourceRealization.obj (TopCat.toSSet.obj X))
      (rationalSourceRealization.obj (TopCat.toSSet.obj Y)) := by
  induction h with
  | rel A B hab =>
    obtain ⟨f, hf⟩ := hab
    have hS := isWeakEquivalence_toSSet_map (TopCat.ofHom f)
      (SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence hf)
    exact TopWE.of_weq _ (rationalSourceRealization_weak _ hS)
  | refl A => exact TopWE.refl _
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The actual GL rational path fibre compares to the rational source
realization of the geometric fibre in each nonzero grade. -/
theorem topGLRationalFibre_topWE (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) {n : ℕ}
    (J : Vec n) (hJ : J ≠ zv (FinPt.of n)) (S : RS n)
    (b : SSet.toTop.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n J).obj (zeroRS n)))
    (w : rationalSourceRealization.obj
      (SR.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n J).obj (zeroRS n)))) :
    TopWE (rationalSourceRealization.obj (TopCat.toSSet.obj (glFib J S)))
      (TopCat.of (fiber (endpointMap
        (plRationalSourceProjection (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT) n J S).hom) w)) := by
  let G := glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT
  let p := TopCat.ofHom (realR G n J (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le n S)))
  let F := TopCat.of (fiber (endpointMap p.hom) b)
  let _ := sc_topSec eT J hJ S
  let _ := sc_topSec eT J hJ (zeroRS n)
  have h := GLTop.topGL_fibType J eT hJ (zeroRS_le n S) b
  let _ : SimplyConnectedSpace F := (sc_iff_of_topWE h).mpr (sc_glFib J S)
  have hC := rationalSourceTopWE h

  exact hC.symm.trans (rationalPathFibre_topWE p b w)

private theorem rationalSectionFibre_topWE {A B : RigSObj.{u}} {f : A ⟶ B}
    (hf : RigSObj.IsEquiv f) (n : ℕ) (J : Vec n) (S : RS n)
    [PathConnectedSpace (rationalSourceRealization.obj ((B.X.sec n J).obj (zeroRS n)))]
    (a : rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))
    (b : rationalSourceRealization.obj ((B.X.sec n J).obj (zeroRS n))) :
    TopWE (TopCat.of (fiber (endpointMap (rationalSourceProjection A n J S).hom) a))
      (TopCat.of (fiber (endpointMap (rationalSourceProjection B n J S).hom) b)) :=
  anchoredTopFibre_topWE (rationalSourceSectionMap f n J S)
    (rationalSourceSectionMap f n J (zeroRS n)) (rationalSourceSectionMap_projection f n J S)
    (rationalSourceSectionMap_weak_of_isEquiv f hf n J S)
    (rationalSourceSectionMap_weak_of_isEquiv f hf n J (zeroRS n)) a b

open private snRationalSection_simplyConnected from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.GLComparison

/-- The original analytic rational path fibre compares to the actual GL
rational path fibre by a zigzag of weak equivalences. -/
theorem analyticTopGLRationalFibre_topWE
    (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ) (J : Vec n) (S : RS n)
    (zA : rationalSourceRealization.obj ((rigSObjAnU.X.sec n J).obj (zeroRS n)))
    (zS : rationalSourceRealization.obj
      (((rowS (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n J).obj (zeroRS n)))
    (zEN : rationalSourceRealization.obj
      (((rowEN (singularAnalyticRealization (𝟭 SSet.{0})) eT₁).X.sec n J).obj (zeroRS n)))
    (w : rationalSourceRealization.obj
      (SR.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃).X.sec n J).obj (zeroRS n)))) :
    TopWE (TopCat.of (fiber (endpointMap (rationalSourceProjection rigSObjAnU n J S).hom) zA))
      (TopCat.of (fiber (endpointMap
        (plRationalSourceProjection (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃) n J S).hom) w)) := by
  let _ := (rationalGLSection_sc_piTwoTorsionFree eT₃ n J (zeroRS n)).1
  let _ := snRationalSection_simplyConnected eT eT₁ eT₃ hzT n J (zeroRS n)
  let f := rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃
  have H := anchoredTopFibre_topWE (rationalKanSectionMap f n J S)
    (rationalKanSectionMap f n J (zeroRS n)) (rationalKanSectionMap_projection f n J S)
    (rationalKanTauTop_weak eT₁ eT₃ n J S) (rationalKanTauTop_weak eT₁ eT₃ n J (zeroRS n))
    zEN w
  have hA := rationalSectionFibre_topWE (isEquiv_anToRealU_SN e0 eT) n J S zA zS
  have hZ := rationalSectionFibre_topWE (isEquiv_rigZ hzT eT₁ eT) n J S zEN zS
  exact hA.trans (hZ.symm.trans H)

end StableAdams.RankOneFiberDegree
