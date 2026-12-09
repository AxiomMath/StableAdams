module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.IntegralUnit
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableRange.SphereSpectrumCubeChart
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
open StableAdams.SectionedFibrationClassification.CBar StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SegalSphereSpectrum.SphereCells
open Simplicial
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

def originalPositiveIntegralChart (m : ℕ) :
    |PtSSet.toSSet.obj (symSphere.E (2*m+2))| ≃ₜ USphere.{1} (2*m+2) :=
  let u := symSphereLevelSph (2*m+1)
  (u.trans (rotateToBasepointHomeomorph (u (symSphere.rb (2*m+2)))
    (StableAdams.NorthPoleCubeCollapse.sphereNorthPole (2*m+2)))).trans (uHomeo _)

theorem originalPositiveIntegralChart_point (m : ℕ) :
    originalPositiveIntegralChart m (symSphere.rb (2*m+2)) = uBase.{1} (2*m+2) := by
  unfold originalPositiveIntegralChart uBase
  simp only [Homeomorph.trans_apply, rotateToBasepointHomeomorph_fst]

variable (p : ℕ) [Fact p.Prime] (m : ℕ)
local notation "T" => commonRealPointed (singularLocalTwoSphere p) m

def originalPositiveIntegralRealUnit : symSphere.realPt (2*m+2) ⟶ T where
  f := (originalPositiveIntegralToSmallSphere p m).comp ⟨_,(originalPositiveIntegralChart m).continuous⟩
  map_pt :=
    (congrArg (originalPositiveIntegralToSmallSphere p m) (originalPositiveIntegralChart_point ..)).trans
      (originalPositiveIntegralToSmallSphere_point p m)

def originalPositiveIntegralSimplicialUnit : symSphere.E (2*m+2) ⟶ PtTop.sing T :=
  symSphere.unitPt _ ≫ PtTop.singMap (originalPositiveIntegralRealUnit p m)

theorem originalPositiveIntegralSimplicialUnit_evaluation :
    SSet.toTop.map (PtSSet.toSSet.map (originalPositiveIntegralSimplicialUnit p m)) ≫
      sSetTopAdj.counit.app (T).X = TopCat.ofHom (originalPositiveIntegralRealUnit p m).f := by
  let f : SSet.toTop.obj (PtSSet.toSSet.obj (symSphere.E (2*m+2))) ⟶ (T).X :=
    TopCat.ofHom (originalPositiveIntegralRealUnit p m).f
  exact (sSetTopAdj.homEquiv _ _).symm_apply_apply f

end StableAdams.EvenPicardSpectrum.MayRectification
