module

import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.RealizedNormalizerAction
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.RealizedNormalizerAction
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.RealizationComparison
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.WeakEquivalenceIso
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Coefficients.NormalizedHomologyIso
public import Batteries.Tactic.OpenPrivate
public import StableAdams.AlgebraicTopology.Localization.Sphere.SelfMapDegree.EuclideanSphere
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad

@[expose] public section

/-!
# The homology of the raw positive analytic sphere

The May leg and the two comparisons from the E sphere identify the raw
diagonal with the homology of the compactified complex representation.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory
open TauCeti StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSS
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.SimplicialSpaceRealization

noncomputable section
set_option maxHeartbeats 2600000

namespace StableAdams.RankOneFiberDegree

open private sphZ sphZ_weak sphTau sphTau_weak from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.RealizedNormalizerAction

private def compactifiedComplexSphereHomeomorph (m : ℕ) :
    CS (Fin (m + 1)) ≃ₜ TopCat.sphere.{0} (2 * (m + 1)) := by
  let e : CS (Fin (m + 1)) ≃ₜ Metric.sphere
      (0 : EuclideanSpace ℝ (Fin (2 * (m + 1) + 1))) 1 := by
    let h : 2 * Fintype.card (Fin (m + 1)) + 1 = 2 * (m + 1) + 1 :=
      congrArg (fun n => 2 * n + 1) (Fintype.card_fin (m + 1))
    exact (csHomeo (Fin (m + 1))).trans
      (StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.unitSphereHomeomorphOfLinearIsometryEquiv
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)))
  exact e.trans ((LocalizedSphereDegree.uHomeo.{0} _).trans (diskBoundaryHomeomorph _).symm)

/-- The normalized homology of the raw object coordinate is the ordinary
singular homology of the sphere of twice its complex grade. -/
def positiveAnalyticSphereRaw_homologyIso (R : Type) [CommRing R] (k m : ℕ) :
    NH R k (diagSing (sphTop (m + 1))) ≅ mathlibH R (TopCat.sphere.{0} (2 * (m + 1))) k := by
  let S := TopCat.of (Qk (sphTop (m + 1)))
  let E := TopCat.of (enBlock.Xr (m + 1))
  let C₀ := TopCat.of (CS (Fin (m + 1)))
  let X := TopCat.sphere.{0} (2 * (m + 1))
  let z : E ⟶ S := TopCat.ofHom (sphZ m)
  let t : E ⟶ C₀ := TopCat.ofHom (sphTau m)
  let e := compactifiedComplexSphereHomeomorph m
  let c : C₀ ⟶ X := TopCat.ofHom ⟨e, e.continuous⟩
  exact weakNormalizedHomologyIso R k _ (positiveAnalyticSphereMayComparison_weak m) ≪≫
    (weakSingularHomologyIso R k z (sphZ_weak m)).symm ≪≫
    weakSingularHomologyIso R k t (sphTau_weak m) ≪≫
    weakSingularHomologyIso R k c (isCubicalWeakEquivalence_homeomorph e) ≪≫
    (StableAdams.SuspendedPowerMapDegree.normalizedCoefficientHomologyIso R (TopCat.toSSet.obj X) k).symm

/-- The raw positive sphere has vanishing lower positive singular homology. -/
theorem positiveAnalyticSphereRaw_lowerHomology_isZero (R : Type) [CommRing R] (m k : ℕ)
    (hk : 1 ≤ k) (hkm : k < 2 * (m + 1)) :
    Limits.IsZero (mathlibH R (SSet.toTop.obj (diagSing (sphTop (m + 1)))) k) := by
  let K := diagSing (sphTop (m + 1))
  let S := TopCat.sphere.{0} (2 * (m + 1))
  let e := positiveAnalyticSphereRaw_homologyIso R k m
  let unitIso := weakNormalizedHomologyIso R k (sSetTopAdj.unit.app K)
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit K)
  have hk' : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨j, rfl⟩ := hk'
  have h0 := isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne
    (ModuleCat.of R R) (n := 2 * (m + 1)) (k := j + 1) (by omega)
  let red := (reducedSingularHomologySuccIso (ModuleCat.of R R) j).app S
  exact (((h0.of_iso red.symm).of_iso e).of_iso unitIso.symm).of_iso
    (StableAdams.SuspendedPowerMapDegree.normalizedCoefficientHomologyIso R (TopCat.toSSet.obj (SSet.toTop.obj K)) (j + 1))

/-- The top normalized homology of the raw positive sphere has rank one. -/
def positiveAnalyticSphereRaw_topHomologyIso (R : Type) [CommRing R] (m : ℕ) :
    NH R (2 * (m + 1)) (diagSing (sphTop (m + 1))) ≅ ModuleCat.of R R := by
  let S := TopCat.sphere.{0} (2 * (m + 1))
  let j := 2 * m + 1
  have h : 2 * (m + 1) = j + 1 := by dsimp [j]; omega
  have red : mathlibH R S (2 * (m + 1)) ≅ ModuleCat.of R R := by
    dsimp only [S]
    rw [h]
    exact ((reducedSingularHomologySuccIso (ModuleCat.of R R) j).app _).symm ≪≫
      reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) (j + 1)
  exact positiveAnalyticSphereRaw_homologyIso R (2 * (m + 1)) m ≪≫ red

/-- The realization of the raw diagonal positive sphere is path connected. -/
theorem positiveAnalyticSphereRaw_pathConnected (m : ℕ) :
    PathConnectedSpace (SSet.toTop.obj (diagSing (sphTop (m + 1)))) := by
  let z : C(SSet.toTop.obj (diagSing (sphTop (m + 1))), Qk (sphTop (m + 1))) :=
    (SSet.toTop.map (positiveAnalyticSphereMayComparison m) ≫
    sSetTopAdj.counit.app (TopCat.of (Qk (sphTop (m + 1))))).hom
  have hz : IsCubicalWeakEquivalence z :=
    (SingularCounitTriad.isCubicalWeakEquivalence_counit _).comp
      (weq_real _ (positiveAnalyticSphereMayComparison_weak m))
  let : PathConnectedSpace (TopCat.sphere.{0} (2 * (m + 1))) :=
    TauCeti.TopCat.pathConnectedSpace_diskBoundary (by omega)
  let : PathConnectedSpace (CS (Fin (m + 1))) :=
    (compactifiedComplexSphereHomeomorph m).symm.surjective.pathConnectedSpace
      (compactifiedComplexSphereHomeomorph m).symm.continuous
  let : PathConnectedSpace (enBlock.Xr (m + 1)) := pathConnected_of_weq (sphTau m) (sphTau_weak m)
  let : PathConnectedSpace (Qk (sphTop (m + 1))) := by
    let a := sphZ m
    have ha := sphZ_weak m
    obtain ⟨x⟩ := (inferInstance : Nonempty (enBlock.Xr (m + 1)))
    refine ⟨⟨a x⟩, fun b c => ?_⟩
    obtain ⟨xb, hb⟩ := ha.1 b
    obtain ⟨xc, hc⟩ := ha.1 c
    exact hb.symm.trans (((PathConnectedSpace.joined xb xc).map a.continuous).trans hc)
  exact pathConnected_of_weq z hz

end StableAdams.RankOneFiberDegree
