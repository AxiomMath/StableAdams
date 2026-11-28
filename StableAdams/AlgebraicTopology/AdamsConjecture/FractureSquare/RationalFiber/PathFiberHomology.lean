module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.LocalizationRationalFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.LocalizedGL
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.FiberInclusion
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.Comparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.DiagramFunctor
public import StableAdams.AlgebraicTopology.Localization.Rationalization.UnitNormalizedHomology
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.FiberInclusionWeakEquivalence
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rational homology of a path fibre of the simply connected GL row

Use the endpoint Serre fibration of the original projection. The
rationalized inclusion is the strict fibre comparison in this model.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

universe u

namespace StableAdams.RankOneFiberDegree

private def rationalSourceSingularHomologyIso (X : TopCat.{u}) [SimplyConnectedSpace X] (k : ℕ) :
    NH Qu.{u} k (TopCat.toSSet.obj X) ≅
      NH Qu.{u} k (TopCat.toSSet.obj (rationalSourceRealization.obj (TopCat.toSSet.obj X))) := by
  let K := TopCat.toSSet.obj X
  let _ := sc_sing X
  let x : K _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm (Classical.choice (inferInstance : Nonempty X))
  let h := pi01_of_sc K
  exact (weakSingularHomologyIso Qu.{u} k (sSetTopAdj.counit.app X)
    (SingularCounitTriad.isCubicalWeakEquivalence_counit X)).symm ≪≫
    rationalUnitNormalizedHomologyIso K x h.1 h.2 k ≪≫
    (weakSingularHomologyIso Qu.{u} k (sSetTopAdj.counit.app (rationalRealization.obj K))
      (SingularCounitTriad.isCubicalWeakEquivalence_counit _)).symm

private theorem constantFibreComparison_weak_at {X E B : Type u}
    [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace B]
    (j : C(X, E)) (p : C(E, B)) {b b' : B} (h : b = b')
    (hz : ∀ x, p (j x) = b) (hz' : ∀ x, p (j x) = b') :
    IsCubicalWeakEquivalence (cmp₀ j p b hz) →
      IsCubicalWeakEquivalence (cmp₀ j p b' hz') := by
  subst b'
  exact id

private theorem rationalizedStrictFibreInclusion_weak {E B : TopCat.{u}} (q : E ⟶ B)
    (b : B) (hq : IsSerreFibration q.hom)
    [SimplyConnectedSpace E] [SimplyConnectedSpace B] [SimplyConnectedSpace (fiberTop q b)] :
    IsCubicalWeakEquivalence (rationalSourceFibreInclusion
      (strictFibreSingularInclusion q b) (TopCat.toSSet.map q) (strictFibreSingularBase b)
      (strictFibreSingular_zero q b)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := fiberTop q b
  let _ := sc_sing F
  let _ := sc_sing E
  let _ := sc_sing B
  let x : (TopCat.toSSet.obj F) _⦋0⦌ :=
    TopCat.toSSetObj₀Equiv.symm (Classical.choice (inferInstance : Nonempty F))
  refine rationalSourceFibreInclusion_weak_of_kan _ _ x _ _ ?_
  unfold realizedConstFibreInclusion
  exact constantFibreComparison_weak_at _ _
    (ModP.realPt_eq_unit (TopCat.toSSet.obj B) (strictFibreSingularBase b))
    _ _ (singularStrictFibreComparison_weak 2 q b hq)

/-- For simply connected total space, base and path fibre, ordinary
rational homology of the path fibre identifies with that of the rational
source projection at any rational anchor. -/
def rationalPathFibreHomologyIso {E B : TopCat.{u}} (p : E ⟶ B) (b : B)
    [SimplyConnectedSpace E] [SimplyConnectedSpace B]
    [SimplyConnectedSpace (fiber (endpointMap p.hom) b)]
    (w : rationalSourceRealization.obj (TopCat.toSSet.obj B)) (k : ℕ) :
    NH Qu.{u} k (TopCat.toSSet.obj (TopCat.of (fiber (endpointMap p.hom) b))) ≅
      homotopyFibreHomology Qu.{u} k (rationalSourceRealization.map (TopCat.toSSet.map p)).hom w := by
  let q := TopCat.ofHom (endpointMap p.hom)
  let c := TopCat.ofHom (mappingPathConst p.hom)
  let C := rationalSourceRealization.map (TopCat.toSSet.map c)
  let F := fiberTop q b
  let _ : SimplyConnectedSpace F :=
    inferInstanceAs (SimplyConnectedSpace (fiber (endpointMap p.hom) b))
  let _ : SimplyConnectedSpace (mappingPath p.hom) := sc_of_weq_rev (mappingPathPr p.hom)
    (isCubicalWeakEquivalence_mappingPathPr _)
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
  let ψ := anchoredTopFibreMap Qu.{u} k C (𝟙 _) hs w bR
  have hψ : IsIso ψ := anchoredTopFibreMap_isIso _ _ _ _ _ _ _ hw
    (isCubicalWeakEquivalence_id _)
  let i := rationalSourceFibreInclusion
    (strictFibreSingularInclusion q b) (TopCat.toSSet.map q) (strictFibreSingularBase b)
    (strictFibreSingular_zero q b)
  exact rationalSourceSingularHomologyIso F k ≪≫
    weakSingularHomologyIso Qu.{u} k (TopCat.ofHom i)
      (rationalizedStrictFibreInclusion_weak q b (isSerreFibration_endpointMap p.hom)) ≪≫
    (asIso ψ).symm

/-- The exact GL rational-source fibre has the rational homology of the
actual geometric fibre in every positive grade. -/
def topGLRationalFibreHomologyIso (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) {n : ℕ}
    (J : Vec n) (hJ : J ≠ zv (FinPt.of n)) (S : RS n)
    (b : SSet.toTop.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n J).obj (zeroRS n)))
    (w : rationalSourceRealization.obj
      (SR.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n J).obj (zeroRS n)))) (k : ℕ) :
    NH Qu.{1} k (TopCat.toSSet.obj (TopCat.of (fiber
      (endpointMap (realR (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT) n J
        (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le n S)))) b))) ≅
      homotopyFibreHomology Qu.{1} k
        (plRationalSourceProjection (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT) n J S).hom w := by
  let G := glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT
  let p := TopCat.ofHom (realR G n J (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le n S)))
  let _ := sc_topSec eT J hJ S
  let _ := sc_topSec eT J hJ (zeroRS n)
  let _ : SimplyConnectedSpace (fiber (endpointMap p.hom) b) :=
    (sc_iff_of_topWE (GLTop.topGL_fibType J eT hJ (zeroRS_le n S) b)).mpr (sc_glFib J S)
  exact rationalPathFibreHomologyIso p b w k

end StableAdams.RankOneFiberDegree
