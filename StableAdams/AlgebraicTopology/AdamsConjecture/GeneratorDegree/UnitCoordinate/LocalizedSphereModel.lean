module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.FirstPowerRealization
public import StableAdams.Topology.Sphere.CubeQuotient.TopCatSphere
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.Basic
public import StableAdams.AlgebraicTopology.Localization.Sphere.TwoSphere.LocalSuspensionSpectrum
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.SectionDiagram
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.AlgebraicTopology.Localization.UniverseInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero StableAdams.EvenPicardSpectrum.MayRectification

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar

private abbrev originalStrictPtSphere : PtSp.{0} := StableAdams.LocalizationTelescopeStages.UnitTransport.forget.obj originalSphere
local instance : TopologicalSpace originalStrictPtSphere.carrier := originalStrictPtSphere.top

variable (p : ℕ) [Fact p.Prime]
local notation "factors" => StableAdams.RankOneFiberDegree.rankOneFactors (singularLocalTwoSphere p) rankOne

private theorem exists_literalRankOneLocalizationComparison :
    ∃ model : BasedHomotopyEquiv (localizedSphere p) (LS (SP p) euclideanRankOneSphere)
        (localizedSphere p).pt (lsBase (SP p) euclideanRankOneSphere),
      model.toFun.comp (eta (SP p) originalStrictPtSphere) =
        (eta (SP p) euclideanRankOneSphere).comp ⟨cubeSphereEuclidean 1, (cubeSphereEuclidean 1).continuous⟩ ∧
      model.invFun.comp (eta (SP p) euclideanRankOneSphere) =
        (eta (SP p) originalStrictPtSphere).comp ⟨(cubeSphereEuclidean 1).symm, (cubeSphereEuclidean 1).symm.continuous⟩ :=
  exists_basedEquiv_strictLocalization (SP p) originalStrictPtSphere euclideanRankOneSphere
    (cubeSphereEuclidean 1) (cubeSphereEuclidean_base 1)

def literalRankOneLocalizationComparison := (exists_literalRankOneLocalizationComparison p).choose

def literalRankOneRealizationHomeo (slot : Fin 1) :
    (factors).Y slot ≃ₜ SSet.toTop.obj (PtSSet.toSSet.obj (singularLocalTwoSphere p)) := by
  obtain rfl := Subsingleton.elim slot (0 : Fin 1)
  exact unaryRealHomeo (singularLocalTwoSphere p)

theorem literalRankOneRealizationHomeo_base (slot : Fin 1) :
    literalRankOneRealizationHomeo p slot ((factors).y₀ slot) = PtSSet.realBase (singularLocalTwoSphere p) := by
  obtain rfl := Subsingleton.elim slot (0 : Fin 1)
  exact unaryRealHomeo_base (singularLocalTwoSphere p)

private def literalRankOneRealizationEquiv (slot : Fin 1) :
    BasedHomotopyEquiv ((factors).Y slot) (SSet.toTop.obj (PtSSet.toSSet.obj (singularLocalTwoSphere p)))
      ((factors).y₀ slot) (PtSSet.realBase (singularLocalTwoSphere p)) :=
  literalRankOneRealizationHomeo_base p slot ▸
    StableAdams.ArithmeticFractureSquare.CWCat.basedOfHomeomorph (literalRankOneRealizationHomeo p slot) ((factors).y₀ slot)

private def canonicalSphereCounitEquiv := (exists_original_strict_sphere_counit_equiv p).choose

universe u

def literalRankOneFactorModel (slot : Fin 1) :
    BasedHomotopyEquiv ((factors).Y slot) (localizedSphere p) ((factors).y₀ slot) (localizedSphere p).pt :=
  (literalRankOneRealizationEquiv p slot).trans
    ((canonicalSphereCounitEquiv p).trans (literalRankOneLocalizationComparison p).symm)

end StableAdams.SectionedFibrationClassification.CBar
