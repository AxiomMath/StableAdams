module

import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.FiberInsertion
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.FractureDiagramScalar
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.AdamsScalar
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.Diagram
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.FractureDiagramScalar
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.DiagramFunctor
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.Comparison
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.RationalPathFiberEquivalence
import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.FixedPointScalar
import StableAdams.AlgebraicTopology.Localization.Rationalization.HurewiczInjectivity
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.SectionTopClass
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.GLFiberHomotopyGroup
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.RationalGLSectionPiTwo
import StableAdams.AlgebraicTopology.Localization.Rationalization.HurewiczScalar

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The positive unary rational fibre degree with arbitrary coefficients

The actual rational fibre has first nonzero homotopy group ℚ. The
rational scalar therefore determines the scalar over the coefficient
ring used for arithmetic fibre detection.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.RankOneFiberDegree

private theorem rationalSource_firstHomotopy (X : TopCat.{1}) [SimplyConnectedSpace X] (n : ℕ)
    (h : ∀ x : X, (∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) ∧
      Nonempty (Additive (HomotopyGroup (Fin (n + 2)) X x) ≃+ ℤ)) :
    ∀ x : rationalSourceRealization.obj (TopCat.toSSet.obj X),
      (∀ k < n + 2, Subsingleton
        (HomotopyGroup (Fin k) (rationalSourceRealization.obj (TopCat.toSSet.obj X)) x)) ∧
      Nonempty (Additive
        (HomotopyGroup (Fin (n + 2)) (rationalSourceRealization.obj (TopCat.toSSet.obj X)) x) ≃+ ℚ) := by
  let K := TopCat.toSSet.obj X
  let V := SSet.toTop.obj K
  let Y := rationalRealization.obj K
  let Z := rationalSourceRealization.obj K
  let : SimplyConnectedSpace V := sc_sing X
  let x : K _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm (Classical.choice (inferInstance : Nonempty X))
  let v : V := realPt K x
  let w : Y := aU K v
  have hV : TopWE V X :=
    TopWE.of_weq (sSetTopAdj.counit.app X).hom (SingularCounitTriad.isCubicalWeakEquivalence_counit X)
  obtain ⟨low, ⟨e⟩⟩ := (topWE_firstHomotopy_iff hV n ℤ).2 h v
  have hK := pi01_of_sc K
  let _ := kanComplex_ratCompletion K x
  let _ : SSet.KanComplex (ratCompletionFunctor.obj K) := kanComplex_ratCompletion K x
  obtain ⟨t, -⟩ := realTensor (R := ℚ) (ratCompletionUnit K) x n (ratPi K x hK.1 hK.2 n)
  have hlow := rationalUnit_lowerHomotopy_subsingleton K x hK.1 hK.2 n low
  let g : Additive (HomotopyGroup (Fin (n + 2)) Y w) ≃+ ℚ :=
    t.symm.trans ((e.toIntLinearEquiv.rTensor ℚ).toAddEquiv.trans
      (TensorProduct.lid ℤ ℚ).toAddEquiv)
  let : SimplyConnectedSpace Y :=
    (sc_sing_ratSing ⟨X, Classical.choice (inferInstance : Nonempty X)⟩).2
  have hY (y : Y) :
      (∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) Y y)) ∧
      Nonempty (Additive (HomotopyGroup (Fin (n + 2)) Y y) ≃+ ℚ) := by
    let δ := PathConnectedSpace.somePath w y
    refine ⟨fun k hk => ?_, ⟨(basepointChangeMulEquiv δ (n + 2)).symm.toAdditive.trans g⟩⟩
    let : Subsingleton (HomotopyGroup (Fin k) Y w) := hlow k hk
    exact (basepointChange δ k).symm.injective.subsingleton
  have hZ : TopWE Z Y :=
    TopWE.of_weq (sSetTopAdj.counit.app Y).hom (SingularCounitTriad.isCubicalWeakEquivalence_counit Y)
  exact (topWE_firstHomotopy_iff hZ n ℚ).2 hY

open private analyticUnarySection analyticUnaryProj analyticUnaryPower analyticUnarySphereVertex from
  StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.FiberInsertion
open private markedAnalyticRationalVertex markedAnalyticRationalBase_simplyConnected from
  StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.FractureDiagramScalar
open private analyticUnaryRationalPower_square analyticUnaryRationalPower_fixed from
  StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.AdamsScalar

/-- The actual rational analytic path fibre in a positive unary grade is
connected below its first nonzero homotopy group, which is ℚ. -/
theorem positiveAnalyticUnaryRationalFibre_firstHomotopy (m : ℕ)
    (a : rationalSourceRealization.obj
      ((rigSObjAnU.X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1))) :
    let F := TopCat.of (fiber (endpointMap
      (rationalSourceProjection rigSObjAnU 1 (positiveAnalyticUnaryGrade m) rankOneSupport).hom) a)
    ∀ x : F, (∀ k < 2 * m + 2, Subsingleton (HomotopyGroup (Fin k) F x)) ∧
      Nonempty (Additive (HomotopyGroup (Fin (2 * m + 2)) F x) ≃+ ℚ) := by
  let hJ := positiveAnalyticUnaryGrade_ne_zero m
  let g := glFib (positiveAnalyticUnaryGrade m) rankOneSupport
  let _ := sc_glFib (positiveAnalyticUnaryGrade m) rankOneSupport
  let _ := sc_topSec analyticBaseVertex (positiveAnalyticUnaryGrade m) hJ (zeroRS 1)
  let b : SSet.toTop.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) analyticBaseVertex).X.sec
      1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1)) := Classical.choice inferInstance
  let _ := (rationalGLSection_sc_piTwoTorsionFree analyticBaseVertex
    1 (positiveAnalyticUnaryGrade m) (zeroRS 1)).1
  let w : rationalSourceRealization.obj (SR.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) analyticBaseVertex).X.sec
      1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1))) := Classical.choice inferInstance
  let zS := rationalSourceRealization.map ((anToRealU mark0 analyticBaseVertex).φ 1 (positiveAnalyticUnaryGrade m) (zeroRS 1)) a
  let zEN := rationalSourcePoint _ (topENVtx analyticBaseVertex 1 (positiveAnalyticUnaryGrade m) (zeroRS 1))
  let C := @analyticTopGLRationalFibre_topWE mark0 analyticBaseVertex analyticBaseVertex analyticBaseVertex zWeak_singularAnalyticRealization_id 1
    (positiveAnalyticUnaryGrade m) rankOneSupport
  let C₁ := C a
  let C₂ := C₁ zS
  let C₃ := C₂ zEN
  let c := C₃ w
  let gr := topGLRationalFibre_topWE analyticBaseVertex (positiveAnalyticUnaryGrade m) hJ rankOneSupport b w
  have hW := c.trans gr.symm
  let hh := rationalSource_firstHomotopy g (2 * m) (positiveUnaryGLFibre_firstHomotopy m)
  exact (topWE_firstHomotopy_iff hW (2 * m) ℚ).2 hh

private theorem rational_positive_fibre_scalar_coeff (R : Type 1) [CommRing R] (m q : ℕ) (hq : 0 < q) :
    nH R (2 * (m + 1)) (TopCat.toSSet.map (TopCat.ofHom (positiveAnalyticUnaryRationalFibrePower m q hq))) =
      q ^ (m + 1) • 𝟙 _ := by
  let b := markedAnalyticRationalVertex m
  let P := (rationalSourceRealization.map (analyticUnaryProj m)).hom
  let F := TopCat.of (fiber (endpointMap P) b)
  let f : C(F, F) := positiveAnalyticUnaryRationalFibrePower m q hq
  have h := positiveAnalyticUnaryRationalFibre_firstHomotopy m b
  let z : F := positiveAnalyticUnaryRationalFibreIncl m
    (rationalSourcePoint (positiveAnalyticSphereRawU m) (analyticUnarySphereVertex m))
  obtain ⟨hZ, ⟨g⟩⟩ := h z
  have ht (s : ℤ) (hs : s ≠ 0) (v : Additive (HomotopyGroup (Fin (2 * m + 2)) F z))
      (hv : s • v = 0) : v = 0 := by
    apply g.injective
    rw [map_zero]
    have he : (s : ℚ) * g v = 0 := by rw [← zsmul_eq_mul, ← map_zsmul, hv, map_zero]
    exact (mul_eq_zero.mp he).resolve_left (Int.cast_ne_zero.mpr hs)
  have hzero := hZ 0 (Nat.succ_pos _)
  let pzero : HomotopyGroup (Fin 0) F z ≃ ZerothHomotopy F :=
    HomotopyGroup.pi0EquivZerothHomotopy (x := z)
  let : PathConnectedSpace F := pathConnectedSpace_iff_zerothHomotopy.2
    ⟨⟨ZerothHomotopy.mk z⟩, pzero.subsingleton_congr.mp hzero⟩
  have hQ : nH Qu.{1} (2 * (m + 1)) (TopCat.toSSet.map (TopCat.ofHom f)) = q ^ (m + 1) • 𝟙 _ :=
    positiveAnalyticUnaryRationalFibrePower_scalar_of_nonzero_total m q hq
      (positiveAnalyticUnaryInclRigSU_rational_ne_zero m)
  have hd : 2 * (m + 1) = 2 * m + 2 := by omega
  change nH R _ (TopCat.toSSet.map (TopCat.ofHom f)) = _
  rw [hd] at hQ ⊢
  exact firstHomology_scalar_of_rational_scalar R f z (PathConnectedSpace.somePath (f z) z)
    (2 * m) (q ^ (m + 1)) hZ ht hQ

/-- The scalar of the actual rational analytic fibre map over an arbitrary
coefficient ring, with the same marked continuation at every rational anchor. -/
theorem positiveAnalyticUnaryRationalDiagramPower_scalar_coeff (R : Type 1) [CommRing R]
    (m q : ℕ) (hq : 0 < q)
    (w : ((rationalDiagramFunctor (RS 1)).obj (analyticUnarySection m)).obj (zeroRS 1)) :
    let _ : SimplyConnectedSpace
        (((rationalDiagramFunctor (RS 1)).obj (analyticUnarySection m)).obj (zeroRS 1)) :=
      markedAnalyticRationalBase_simplyConnected m
    diagramFibreMap R (2 * (m + 1))
        ((rationalDiagramFunctor (RS 1)).map (analyticUnaryPower m q hq))
        (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le 1 rankOneSupport)) w w =
      q ^ (m + 1) • 𝟙 _ := by
  let _ : SimplyConnectedSpace (rationalSourceRealization.obj ((analyticUnarySection m).obj (zeroRS 1))) :=
    markedAnalyticRationalBase_simplyConnected m
  let a := (rationalSourceRealization.map ((analyticUnaryPower m q hq).app rankOneSupport)).hom
  let c := (rationalSourceRealization.map ((analyticUnaryPower m q hq).app (zeroRS 1))).hom
  let sq := analyticUnaryRationalPower_square m q hq
  let d := 2 * (m + 1)
  let b := markedAnalyticRationalVertex m
  have hf : anchoredHomotopyFibreMap R d a c sq b b = q ^ (m + 1) • 𝟙 _ := by
    rw [anchoredHomotopyFibreMap_eq_fixed _ _ _ _ _ (analyticUnaryRationalPower_fixed m q hq)]
    exact rational_positive_fibre_scalar_coeff R m q hq
  change anchoredHomotopyFibreMap R d a c sq w w = q ^ (m + 1) • 𝟙 _
  exact anchoredHomotopyFibreMap_end_scalar R d a c sq (q ^ (m + 1)) b w hf

end StableAdams.RankOneFiberDegree
