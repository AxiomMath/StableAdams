module

import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Basic
import all TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
import all TauCeti.Topology.Category.TopPair
import all TauCeti.Topology.PathSpace.Moore
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.HomotopyInjective
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizedLegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.GLCollapseSquare
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphericalClass.PowerDetection
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.RationalAnalyticSectionPiTwo
import StableAdams.AlgebraicTopology.Localization.Rationalization.UnitNormalizedHomology
import StableAdams.AlgebraicTopology.Localization.Rationalization.UnitHomology
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.CechBasePoint
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial AlgebraicTopology TauCeti
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.RankOneFiberDegree StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
open StableAdams.ArithmeticFractureSquare.SerreLocal StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.EtaleHomotopyType.Straighten
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder

noncomputable section
universe u
namespace StableAdams.RankOneFiberDegree

private abbrev witnessAt {X : Type u} [TopologicalSpace X] (x : X) (k : ℕ) :=
  ∃ v : Additive (HomotopyGroup (Fin (k+2)) X x), HomotopyGroup.cubicalHurewiczHom (ULift.{u} ℚ) (k+1) v ≠ 0

private theorem witness_forward {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (k : ℕ) (x : X)
    (hf : IsRatHomologyEquiv (TopCat.toSSet.map (TopCat.ofHom f))) (h : witnessAt x k) :
    witnessAt (f x) k := by
  let R := ULift.{u} ℚ
  obtain ⟨v,hv⟩ := h
  refine ⟨Additive.ofMul (HomotopyGroup.map f rfl v.toMul), ?_⟩
  change HomotopyGroup.cubicalHurewicz R (k+1) (HomotopyGroup.map f rfl v.toMul) ≠ 0
  rw [HomotopyGroup.cubicalHurewicz_map]
  let c := HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom f)) (k+2)
  have hi : IsIso (HomologicalComplex.homologyMap ((singularChains R).map (TopCat.ofHom f)) (k+2)) := hf _
  have he := singularCubicalHomologyIso_hom_naturality (k := R) (TopCat.ofHom f) (k+2)
  have : IsIso ((singularCubicalHomologyIso R (TopCat.of X) (k+2)).hom ≫ c) := by
    rw [← he]
    infer_instance
  let _ := IsIso.of_isIso_comp_left (singularCubicalHomologyIso R (TopCat.of X) (k+2)).hom c
  exact fun hzero => hv ((ModuleCat.mono_iff_injective c).1 inferInstance (hzero.trans (map_zero c.hom).symm))

private theorem witness_of_surjective {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (k : ℕ) (x : X)
    (hf : Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k+2)) f (rfl : f x = _)))
    (h : witnessAt (f x) k) :
    witnessAt x k := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := hf v.toMul
  refine ⟨Additive.ofMul w, fun hz => hv ?_⟩
  change HomotopyGroup.cubicalHurewicz _ _ v.toMul = 0
  rw [← hw, ← SimplyConnectedRComparison.map_eq_sffc01 f rfl, HomotopyGroup.cubicalHurewicz_map]
  change HomotopyGroup.cubicalHurewicz (ULift.{u} ℚ) (k+1) w = 0 at hz
  rw [hz, map_zero]


/-- Existence at one basepoint of a class with nonzero rational cubical Hurewicz image. -/
def HasRationalSphericalClass (X : TopCat.{u}) (k : ℕ) : Prop := ∃ x : X, witnessAt x k

/-- Surjectivity on one homotopy group suffices to lift a spherical witness from a path-connected target. -/
theorem hasRationalSphericalClass_of_surjective_at {X Y : TopCat.{u}} [PathConnectedSpace Y]
    (f : C(X,Y)) (k : ℕ) (x : X)
    (hf : Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k+2)) f (rfl : f x = _)))
    (h : HasRationalSphericalClass Y k) : HasRationalSphericalClass X k := by
  obtain ⟨y,v,hv⟩ := h
  let γ := PathConnectedSpace.somePath y (f x)
  exact ⟨x, witness_of_surjective f k x hf ⟨_, fun hz => hv
    ((sphericalWitness_changeBasepoint γ k v.toMul).symm.trans hz)⟩⟩

theorem hasRationalSphericalClass_iff_of_topWE {A B : TopCat.{u}} (h : TopWE A B) (k : ℕ) :
    HasRationalSphericalClass A k ↔ HasRationalSphericalClass B k := by
  induction h with
  | rel X Y hr =>
    obtain ⟨f,hf⟩ := hr
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨f x, witness_forward f k x (isRatHomologyEquiv_of_isWeakEquivalence _
        (isWeakEquivalence_toSSet_map (TopCat.ofHom f)
          (SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence hf))) hx⟩
    · rintro ⟨y,v,hv⟩
      obtain ⟨x,γ⟩ := hf.1 y
      exact ⟨x, witness_of_surjective f k x (hf.2.2 (k+2) x).surjective ⟨_, fun hz => hv
        ((sphericalWitness_changeBasepoint γ.somePath.symm k v.toMul).symm.trans hz)⟩⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem spherical_counit (X : TopCat.{u}) (k : ℕ) :
    HasRationalSphericalClass (SSet.toTop.obj (TopCat.toSSet.obj X)) k ↔ HasRationalSphericalClass X k :=
  hasRationalSphericalClass_iff_of_topWE (TopWE.of_weq (sSetTopAdj.counit.app X).hom
    (SingularCounitTriad.isCubicalWeakEquivalence_counit X)) k

/-- A spherical witness on the integral unary marked GL base supplies one on the actual rational analytic section. -/
theorem markedHatAn_sphericalWitness_of_markedGL (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (J : Vec 1) (k : ℕ)
    (hw : HasRationalSphericalClass (SSet.toTop.obj (markedGLSection 1 J (zeroRS 1))) k) :
    HasRationalSphericalClass (rationalSourceRealization.obj (((AdamsTop.hatAn p (wittComplexEmbedding q)
      (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).X.sec 1 J).obj (zeroRS 1))) k := by
  let L := markedGLSection 1 J (zeroRS 1)
  let y : L _⦋0⦌ := ((tauTop analyticBaseVertex analyticBaseVertex 1 J).app (zeroRS 1)).app _ (topENVtx analyticBaseVertex 1 J (zeroRS 1))
  let K := SR.obj L
  let x := (sSetTopAdj.unit.app L).app _ y
  let Y := SSet.toTop.obj L
  let _ : SimplyConnectedSpace Y := (sc_fin_sec_any analyticBaseVertex J (zeroRS 1) ⟨y⟩).1
  let _ : SimplyConnectedSpace (SSet.toTop.obj K) := sc_sing Y
  have h01 := pi01_of_sc K
  obtain ⟨w,hw'⟩ := (spherical_counit Y k).mpr hw
  have hQ : HasRationalSphericalClass (rationalRealization.obj K) k :=
    ⟨aU K w, witness_forward (aU K) k w (isRatHomologyEquiv_singRealizationMap (ratCompletionUnit K)
      (isRatHomologyEquiv_ratCompletionUnit K x h01.1 h01.2)) hw'⟩
  have h := hatAn_rationalGLSection_topWE p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (canonicalPaperPoint p) (markH p) (markH p) (markL p) (markL p)
    (markR p) (markR p) mark0 analyticBaseVertex (zWeak_actual p) (alphaWeak_SN_actual p) (alphaWeak_EN_actual p)
    hpq (HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p)) analyticBaseVertex analyticBaseVertex zWeak_singularAnalyticRealization_id 1 J (zeroRS 1)
  exact (hasRationalSphericalClass_iff_of_topWE h k).mpr ((spherical_counit _ k).mpr hQ)

end StableAdams.RankOneFiberDegree
