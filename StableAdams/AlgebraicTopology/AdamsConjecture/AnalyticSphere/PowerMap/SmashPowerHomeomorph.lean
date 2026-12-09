module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.TopologicalSpherePower
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.RealizationHomeomorph
public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.CellNaturality
public import Mathlib.Topology.Algebra.Group.Units
public import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.RealizationEquivariance
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The literal analytic power on realized positive sphere grades

The realized analytic sphere is a smash power of the suspension of the complex
units. Under this homeomorphism the power map used by the analytic Adams
operation raises every label to the same power.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare.SuspensionSmash StableAdams.ArithmeticFractureSquare.SphereReal
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.CompactTest Topology

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-- Realize the analytic point model using the suspension-smash coordinates. -/
def analyticSpherePowerHomeomorph (m : ℕ) : Q (sphTop (m + 1)) ≃ₜ X ℂˣ (m + 1) :=
  (TopCat.homeoOfIso (qFunctor.mapIso (sphTopCmp (m + 1))).symm).trans (realHomeo ℂˣ m)

/-- The actual power on the analytic sphere becomes coordinatewise label power. -/
theorem analyticSpherePowerHomeomorph_natural (m q : ℕ) (x : Q (sphTop (m + 1))) :
    analyticSpherePowerHomeomorph m (StableAdams.SimplicialSpaceRealization.map (powTopSK q (m + 1)) x) =
      smashLabelMap (m + 1) (fun z : ℂˣ => z ^ q) (analyticSpherePowerHomeomorph m x) := by
  have h : powTopSK q (m + 1) ≫ (sphTopCmp (m + 1)).inv =
      (sphTopCmp (m + 1)).inv ≫ (sphereModel (m + 1)).map (powTopK q) := by
    simp [powTopSK, Category.assoc]
  have hx := congrArg (fun f => StableAdams.SimplicialSpaceRealization.map f x) h
  rw [StableAdams.SimplicialSpaceRealization.map_comp, StableAdams.SimplicialSpaceRealization.map_comp] at hx
  change realHomeo ℂˣ m
    (StableAdams.SimplicialSpaceRealization.map (sphTopCmp (m + 1)).inv (StableAdams.SimplicialSpaceRealization.map (powTopSK q (m + 1)) x)) =
      smashLabelMap (m + 1) (fun z : ℂˣ => z ^ q)
        (realHomeo ℂˣ m (StableAdams.SimplicialSpaceRealization.map (sphTopCmp (m + 1)).inv x))
  exact (congrArg (realHomeo ℂˣ m) hx).trans
    (realHomeo_natural (G := ℂˣ) m (powTopK q) (StableAdams.SimplicialSpaceRealization.map (sphTopCmp (m + 1)).inv x))

/-- The comparison also identifies the compactly generated realization. -/
def analyticSphereKPowerHomeomorph (m : ℕ) : Qk (sphTop (m + 1)) ≃ₜ X ℂˣ (m + 1) := by
  letI : IsGeneratedBy tests.{0} (X ℂˣ (m + 1)) :=
    isGeneratedBy_of_uCompactlyGeneratedSpace _
  exact (kifyHomeomorph (analyticSpherePowerHomeomorph m)).trans
    (IsGeneratedBy.homeomorph (X := tests.{0}) (Y := X ℂˣ (m + 1)))

/-- The coordinate power identity holds on the compactly generated realization. -/
theorem analyticSphereKPowerHomeomorph_natural (m q : ℕ) (x : Qk (sphTop (m + 1))) :
    analyticSphereKPowerHomeomorph m (kmap (powTopSK q (m + 1)) x) =
      smashLabelMap (m + 1) (fun z : ℂˣ => z ^ q) (analyticSphereKPowerHomeomorph m x) :=
  analyticSpherePowerHomeomorph_natural m q (WithGeneratedByTopology.equiv x)

end StableAdams.ArithmeticFractureSquare.PointNerve
