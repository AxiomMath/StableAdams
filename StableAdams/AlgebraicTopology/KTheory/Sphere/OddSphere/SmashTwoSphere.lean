module

public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.SphereBasepointEquiv
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import StableAdams.Topology.Homotopy.Cofibration.Wedge.CircleSphereTwo
public import StableAdams.Topology.Homotopy.Cofibration.ConeQuotient.ConeToQuotient
public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Homeomorph
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The literal sphere-by-Bott smash quotient

The complement of the two-axis fat wedge in `S^d × S²` is the product of
two stereographic coordinate spaces of dimensions `d` and `2`. Its one-point
compactification is the literal metric sphere `S^(d+2)`. This identifies
the group used by the generic cofiber sequence with the precise sphere type
needed for odd K₀ induction.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottOddSphereGroups

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConeSmashHEP
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleBottSmash

/-- Stereographic coordinates on the open complement of the actual two-axis
fat wedge in a literal sphere times the Bott two-sphere. -/
def puncturedSphereBottPairHomeomorph (d : ℕ) (a : Sphere d) :
    OpenComplement (FatWedge.Space a bottNorth) ≃ₜ
      EuclideanSpace ℝ (Fin d) × PlaneTwo := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨by simp⟩
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨by simp⟩
  let e := (stereographic' d a).prod (stereographic' 2 bottNorth)
  have hsource : (FatWedge.Space a bottNorth)ᶜ = e.source := by
    ext p
    simp [FatWedge.Space, e, stereographic'_source, not_or]
  have htarget : e.target = Set.univ := by
    simp [e, stereographic'_target]
  exact (Homeomorph.setCongr hsource).trans
    ((e.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr htarget).trans (Homeomorph.Set.univ _)))

/-- The one-point complement quotient of the actual sphere/Bott fat wedge
is the benchmark's literal Euclidean `S^(d+2)`. -/
def sphereBottSmashSphere (d : ℕ) (a : Sphere d) :
    OnePoint (OpenComplement (FatWedge.Space a bottNorth)) ≃ₜ
      Sphere (d + 2) := by
  have hdim :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × PlaneTwo) + 1 =
        Fintype.card (Fin ((d + 2) + 1)) := by
    simp [PlaneTwo]
  exact (puncturedSphereBottPairHomeomorph d a).onePointCongr.trans
    (onePointEquivSphereOfFinrankEq hdim)

/-- Transport the reduced finite-projection group at the quotient point to
the canonical point of the exact literal `S^(d+2)`. -/
def sphereBottSmashReducedKZeroEquiv (d : ℕ) (a : Sphere d) :
    ReducedKZeroSpace
        (OnePoint (OpenComplement (FatWedge.Space a bottNorth)))
        OnePoint.infty ≃+
      ReducedKZeroSpace (Sphere (d + 2)) (spherePoint (d + 2)) :=
  (ReducedKZeroSpace.homeomorphEquiv (sphereBottSmashSphere d a)
    OnePoint.infty).trans
    (sphereReducedKZeroBasepointEquiv (d + 2) (by omega)
      (sphereBottSmashSphere d a OnePoint.infty) (spherePoint (d + 2)))

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottOddSphereGroups
