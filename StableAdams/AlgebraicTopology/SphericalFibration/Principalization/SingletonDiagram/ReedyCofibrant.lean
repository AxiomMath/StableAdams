module

public import StableAdams.Topology.Category.CGWH.Colimits
public import StableAdams.Topology.Category.CGWH.HasLimits
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.LatchingObject
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.CoordinateSubspace
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.Basic

@[expose] public section

/-!
# CGWH morphisms from continuous maps

The category `CGWH = StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.CGWH`
has all small limits and colimits, in particular those indexed by categories in universe zero.
`homC f` is the CGWH morphism given by a continuous map `f` of the underlying spaces, with
`cgwhToTop.map (homC f) = TopCat.ofHom f` (`map_homC`, `homC_apply`).
-/

open CategoryTheory Limits Set Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Reedy HomotopicalAlgebra
open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.TopModel

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

instance hasColimitsOfSize_CGWH_zero : HasColimitsOfSize.{0, 0} CGWH.{u} := hasColimitsOfSizeShrink.{0, 0, u, u} _
instance hasLimitsOfSize_CGWH_zero : HasLimitsOfSize.{0, 0} CGWH.{u} := hasLimitsOfSizeShrink.{0, 0, u, u} _

/-! ### CGWH morphisms from continuous maps -/

/-- A CGWH morphism given by a continuous map of the underlying spaces. -/
def homC {X Y : CGWH.{u}} (f : C(cgwhToTop.obj X, cgwhToTop.obj Y)) : X ⟶ Y := cgwhToTop.preimage (TopCat.ofHom f)

theorem map_homC {X Y : CGWH.{u}} (f : C(cgwhToTop.obj X, cgwhToTop.obj Y)) :
    cgwhToTop.map (homC f) = TopCat.ofHom f := Functor.map_preimage _ _

theorem homC_apply {X Y : CGWH.{u}} (f : C(cgwhToTop.obj X, cgwhToTop.obj Y)) (x : cgwhToTop.obj X) :
    (cgwhToTop.map (homC f)) x = f x := by rw [map_homC]; rfl

variable {n : ℕ} (Yf : CWFactors.{u} n)

attribute [local instance] StableAdams.SectionedFibrationClassification.Reedy.hasPushouts_of_small

end StableAdams.ConnectiveComplexKTheory.Principalization
