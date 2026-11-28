module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.EuclideanTwoSphere
public import StableAdams.AlgebraicTopology.FractureSquare.HomotopyGroups
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPowerUnit.Localization
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Diagram
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.RealizedSmashPower
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
public import StableAdams.Topology.CWComplex.HomotopyType.Pointed
public import StableAdams.AlgebraicTopology.Completion.Rational.HomotopyGroups
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Topology
public import StableAdams.Topology.Homotopy.Cube.Disk
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.SmashPowerIso
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower
open StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.SectionedSmashFibration StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.TransportedSphereUnitHomology
open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.CWFlatSmash

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.SectionedFibrationClassification.CBar

local notation "A" => euclideanRankOneSphere

/-- The strict p-local sphere with the image of the original pole under stage zero. -/
def strictLocalSphereTop (p : ℕ) [Fact p.Prime] : PtTop.{1} :=
  ⟨TopCat.of (LS (SP p) A), lsBase (SP p) A⟩

/-- A concrete universe-one pointed simplicial model of the p-local two-sphere. -/
def singularLocalTwoSphere (p : ℕ) [Fact p.Prime] : SmashPow.PtSSet.{1} :=
  PtTop.sing (strictLocalSphereTop p)

private abbrev sphereRealization (p : ℕ) [Fact p.Prime] :=
  RP (singularLocalTwoSphere p)

private def sphereCounit (p : ℕ) [Fact p.Prime] :
    C((sphereRealization p).X, LS (SP p) A) :=
  (sSetTopAdj.counit.app (strictLocalSphereTop p).X).hom

private theorem sphere_counit_base (p : ℕ) [Fact p.Prime] :
    sphereCounit p (sphereRealization p).pt = lsBase (SP p) A := by
  change sphereCounit p (realBase (singularLocalTwoSphere p)) = _
  rw [DegreewiseHammockComparison.realBase_eq_simplex _ default]
  refine Eq.trans (congrArg (sphereCounit p) ?_)
    (StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop.counit_vertex' (strictLocalSphereTop p).X
      (strictLocalSphereTop p).pt)
  exact (TopCat.toSSetObj₀Equiv_eq_toSSetObjEquivSet _ _).symm

/-- The actual realization counit exhibits this simplicial model as the based local sphere. -/
theorem exists_original_strict_sphere_counit_equiv (p : ℕ) [Fact p.Prime] :
    ∃ e : BasedHomotopyEquiv (RP (singularLocalTwoSphere p)).X (LS (SP p) A)
      (RP (singularLocalTwoSphere p)).pt (lsBase (SP p) A),
      e.toFun = (sSetTopAdj.counit.app (strictLocalSphereTop p).X).hom := by
  let K := toSSet.obj (singularLocalTwoSphere p)
  letI : SimplyConnectedSpace (A).carrier := sphere_simplyConnected 2 (by decide)
  letI : T2Space (A).carrier := by
    change T2Space (TopCat.sphere.{1} 2)
    unfold TopCat.sphere
    infer_instance
  letI : CWComplex (Set.univ : Set (A).carrier) :=
    (LocalizedSmashUnit.euclideanSphere_cw 2).some
  have hAcw : Telescope.HasPointedCWType (A).carrier (A).base :=
    CWCat.hasPointedCWType_of_cw inferInstance (A).base
  obtain ⟨hCW, hHEP⟩ := StrictLocalization.hasPointedCWType_LS (SP p) A
    (sphere_pointHEP 2 (A).base) hAcw
  apply CWHEP.exists_basedHomotopyEquiv_of_weakEquivalence_cwType
    (ModP.isClosedHEP_real K (sphereRealization p).pt) hHEP
    (CWHEP.PointedCWHomotopyType.hasCWType_of_hasPointedCWType
      (ModP.hasPointedCWType_real K (sphereRealization p).pt))
    (CWHEP.PointedCWHomotopyType.hasCWType_of_hasPointedCWType hCW) (sphereCounit p) (sphere_counit_base p)
  exact SingularCounitTriad.isCubicalWeakEquivalence_counit (strictLocalSphereTop p).X

private def sphereCounitEquiv (p : ℕ) [Fact p.Prime] :
    BasedHomotopyEquiv (sphereRealization p).X (LS (SP p) A)
      (sphereRealization p).pt (lsBase (SP p) A) :=
  Classical.choose (exists_original_strict_sphere_counit_equiv p)

private def rankRVToFlat (X : SmashPow.PtSSet.{1}) (m : ℕ) :
    RV X (m + 1) ≃ₜ Q (RP X) (m + 1) :=
  fxFlatHomeo X m

private theorem rank_rv_to_flat_base (X : SmashPow.PtSSet.{1}) (m : ℕ) :
    rankRVToFlat X m (rpt X (m + 1)) = CWFlatSmash.base (RP X) (m + 1) := by
  have he : fxPowHomeo X m (rpt X (m + 1)) = realBase (spow X m) := by
    exact realBase_map' (fxPowIso X m).hom
  apply (positiveHomeo (RP X) m).injective
  change positiveHomeo (RP X) m
    ((positiveHomeo (RP X) m).symm (powHomeo X m (fxPowHomeo X m (rpt X (m + 1))))) = _
  rw [Homeomorph.apply_symm_apply, he, powHomeo_realBase]
  exact (positiveHomeo_base (RP X) m).symm

local notation "A[" m "]" =>
  pointedSphere (2 * (m + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (m + 1))))

/-- The positive-rank realized power receives the based comparison from the localized even sphere. -/
def originalJStrictSpherePositiveMap (p : ℕ) [Fact p.Prime] (m : ℕ) :
    C(LS (SP p) (A[m]), RV (singularLocalTwoSphere p) (m + 1)) := by
  let X := singularLocalTwoSphere p
  let B := sphereRealization p
  let K := toSSet.obj X
  letI : T2Space B.X := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space K
  letI : CWComplex (Set.univ : Set B.X) := StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex K
  exact ((rankRVToFlat X m).symm : C(_, _)).comp
    (LocalizedSmashUnit.reflectedUnitBasedEquiv (SP p) (A).base B (sphereCounitEquiv p) m).toFun

theorem original_strict_sphere_positive_map_mark (p : ℕ) [Fact p.Prime] (m : ℕ) :
    originalJStrictSpherePositiveMap p m (lsBase (SP p) (A[m])) =
      rpt (singularLocalTwoSphere p) (m + 1) := by
  let X := singularLocalTwoSphere p
  let B := sphereRealization p
  let K := toSSet.obj X
  letI : T2Space B.X := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space K
  letI : CWComplex (Set.univ : Set B.X) := StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex K
  let e := LocalizedSmashUnit.reflectedUnitBasedEquiv (SP p) (A).base B (sphereCounitEquiv p) m
  change (rankRVToFlat X m).symm (e.toFun (lsBase (SP p) (A[m]))) = _
  rw [e.map_base, ← rank_rv_to_flat_base X m, Homeomorph.symm_apply_apply]

theorem original_strict_sphere_positive_map_weak (p : ℕ) [Fact p.Prime] (m : ℕ) :
    IsCubicalWeakEquivalence (originalJStrictSpherePositiveMap p m) := by
  let X := singularLocalTwoSphere p
  let B := sphereRealization p
  let K := toSSet.obj X
  letI : T2Space B.X := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space K
  letI : CWComplex (Set.univ : Set B.X) := StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex K
  let e := LocalizedSmashUnit.reflectedUnitBasedEquiv (SP p) (A).base B (sphereCounitEquiv p) m
  exact (isCubicalWeakEquivalence_homeomorph (rankRVToFlat X m).symm).comp
    (isCubicalWeakEquivalence_of_homotopyEquiv
      ⟨e.toFun, e.invFun, ⟨e.left.toHomotopy⟩, ⟨e.right.toHomotopy⟩⟩)

end StableAdams.SectionedFibrationClassification.CBar
