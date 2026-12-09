module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.CechZigzagEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.Basic
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Coend.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.RigidNerve.Proper
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.SingularRealizationEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.LocallyCompactHausdorff
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Properness of the actual analytic rigid nerves of `(E, N)` and `(S, N)`

The generic `Proper.isProper_rigN` instantiated at the actual systems: the block presentations
`enBlock`, `snBlock`, the well-pointedness of the label groups at `1` (`enGroupConds.hep`,
`snGroupConds.hep`) and the CGWH property (`isCGWH_nEN`, `isCGWH_nSN`). Every `n`, every grading
(zero grades included) and every rigid subset `S` (including `∅`).
-/

open CategoryTheory StableAdams.SimplicialSpaceRealization

namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

open GradedPermCat

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- **The actual analytic rigid nerve of `(E, N)` is proper.** -/
theorem isProper_nEN : IsProperSimplicialSpace (anSO (nEN J S)) := by
  have B : BlockPres fixedEN := enBlock
  have hep : ∀ i, PointHEP.{0} (fixedEN.GP i) 1 := enGroupConds.hep
  have hc : IsCGWHSimplicial (anSO (fixedEN.rigN J S)) := isCGWH_nEN J S
  have h1 : ∀ i s, LocallyCompactSpace (fixedEN.XP i s) := inferInstance
  have h2 : ∀ i s, T2Space (fixedEN.XP i s) := inferInstance
  have h3 : ∀ i, LocallyCompactSpace (fixedEN.GP i) := inferInstance
  have h4 : ∀ i, T2Space (fixedEN.GP i) := inferInstance
  exact @Proper.isProper_rigN fixedEN h1 h2 h3 h4 B hep n J S hc

/-- **The actual analytic rigid nerve of `(S, N)` is proper.** -/
theorem isProper_nSN : IsProperSimplicialSpace (anSO (nSN J S)) := by
  have B : BlockPres fixedSN := snBlock
  have hep : ∀ i, PointHEP.{0} (fixedSN.GP i) 1 := snGroupConds.hep
  have hc : IsCGWHSimplicial (anSO (fixedSN.rigN J S)) := isCGWH_nSN J S
  have h1 : ∀ i s, LocallyCompactSpace (fixedSN.XP i s) := inferInstance
  have h2 : ∀ i s, T2Space (fixedSN.XP i s) := inferInstance
  have h3 : ∀ i, LocallyCompactSpace (fixedSN.GP i) := inferInstance
  have h4 : ∀ i, T2Space (fixedSN.GP i) := inferInstance
  exact @Proper.isProper_rigN fixedSN h1 h2 h3 h4 B hep n J S hc

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
