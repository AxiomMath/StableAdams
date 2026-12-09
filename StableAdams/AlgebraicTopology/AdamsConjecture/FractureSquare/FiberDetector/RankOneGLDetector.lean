module

public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
public import StableAdams.AlgebraicTopology.FractureSquare.RationalProjection.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.SectionInsertion
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.ReplacedProjection
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.LocalizedGL
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.FractureSquare.RationalProjection.MappingPathFiberHomologyMono
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.GLFiberHomotopyGroup
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual localized-to-rational detector in each positive unary grade

The geometric homotopy fibre has first nonzero homotopy group ℤ. The
localized path-fibre comparison therefore detects its first positive
homology over the localized coefficient ring.
-/

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SerreLocal StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison TauCeti

noncomputable section
set_option maxHeartbeats 1800000

namespace StableAdams.RankOneFiberDegree

/-- The actual unlocalized unary projection in positive rank. -/
abbrev positiveUnaryTopGLProjection (m : ℕ) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :=
  realizedProjection (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT) 1 (positiveAnalyticUnaryGrade m) rankOneSupport

private theorem integerTorsionFree_of_addEquiv {A : Type 1} [AddCommGroup A] (e : A ≃+ ℤ)
    (s : ℤ) (hs : s ≠ 0) (a : A) (ha : s • a = 0) : a = 0 := by
  apply e.injective
  rw [map_zero]
  have eq : s * e a = 0 := by
    rw [← Int.zsmul_eq_mul, ← map_zsmul, ha, map_zero]
  exact (mul_eq_zero.mp eq).resolve_left hs

private theorem pURational_firstHomotopy_mono (p : ℕ) [Fact p.Prime]
    {E B I : TopCat.{1}} (f : E ⟶ B) (b : B) [SimplyConnectedSpace E] [SimplyConnectedSpace B]
    [SimplyConnectedSpace I] (n : ℕ)
    (hF : TopWE (TopCat.of (fiber (endpointMap f.hom) b)) I)
    (hI : ∀ k, Module.Finite ℤ (SerreSS.singH (ULift.{1} ℤ) I k))
    (hE : ∀ k, Module.Finite ℤ (SerreSS.singH (ULift.{1} ℤ) E k))
    (hB : ∀ k, Module.Finite ℤ (SerreSS.singH (ULift.{1} ℤ) B k))
    (h : ∀ v : I, (∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) I v)) ∧
      Nonempty (Additive (HomotopyGroup (Fin (n + 2)) I v) ≃+ ℤ)) :
    Mono (nH (RP.{1} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom
      (pURationalFibreProjection p (TopCat.toSSet.map f)
        (realPt _ (strictFibreSingularBase b)))))) := by
  let F := TopCat.of (fiber (endpointMap f.hom) b)
  let : SimplyConnectedSpace F := (sc_iff_of_topWE hF).2 inferInstance
  let xF : (TopCat.toSSet.obj F) _⦋0⦌ :=
    TopCat.toSSetObj₀Equiv.symm (Classical.choice (inferInstance : Nonempty F))
  let X := SSet.toTop.obj (TopCat.toSSet.obj F)
  let v : X := realPt _ xF
  have hX : TopWE X I :=
    (TopWE.of_weq (sSetTopAdj.counit.app F).hom
      (SingularCounitTriad.isCubicalWeakEquivalence_counit F)).trans hF
  obtain ⟨low, ⟨e⟩⟩ := (topWE_firstHomotopy_iff hX n ℤ).2 h v
  exact pURationalMappingPathFibreProjection_normalizedHomology_mono p f b xF
    ((fh_iff_of_topWE hF).2 hI) hE hB n low (integerTorsionFree_of_addEquiv e)

/-- In the first positive fibre degree, the actual localized unary GL
projection to its rational comparison is a homology monomorphism. -/
theorem positiveUnaryTopGL_rationalFibreProjection_mono (p : ℕ) [Fact p.Prime]
    (m : ℕ) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (b : SSet.toTop.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec
      1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1))) :
    Mono (nH (RP.{1} p) (2 * m + 2) (TopCat.toSSet.map (TopCat.ofHom
      (pURationalFibreProjection p (TopCat.toSSet.map (positiveUnaryTopGLProjection m eT))
        (realPt _ (strictFibreSingularBase b)))))) := by
  let hJ := positiveAnalyticUnaryGrade_ne_zero m
  let f := positiveUnaryTopGLProjection m eT
  let hE := sc_topSec eT (positiveAnalyticUnaryGrade m) hJ rankOneSupport
  let hB := sc_topSec eT (positiveAnalyticUnaryGrade m) hJ (zeroRS 1)
  let hI := sc_glFib (positiveAnalyticUnaryGrade m) rankOneSupport
  let hF := GLTop.topGL_fibType (positiveAnalyticUnaryGrade m) eT hJ rankOneSupport_zero b
  let hHI := fh_glFib (positiveAnalyticUnaryGrade m) rankOneSupport
  let hHE := fin_topSec eT (positiveAnalyticUnaryGrade m) hJ rankOneSupport
  let hHB := fin_topSec eT (positiveAnalyticUnaryGrade m) hJ (zeroRS 1)
  let detector := @pURational_firstHomotopy_mono p _ _ _ _ f b hE hB hI (2 * m)
  let fiberDetector := detector hF
  exact fiberDetector hHI hHE hHB (positiveUnaryGLFibre_firstHomotopy m)

end StableAdams.RankOneFiberDegree
