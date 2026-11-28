module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.CechZigzagEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.ZigzagToDGL
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.Basic
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.RigidNerve.Proper
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.SingularRealizationEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.LocallyCompactHausdorff
import StableAdams.Topology.CWComplex.Attachment.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The `(D, GL)` rigid nerve: CGWH and properness

* `nDGL J S`, the actual analytic rigid nerve of `(D, GL)`, and `tauNerve J S : nEN J S ⟶ nDGL J S`, the
  rigid nerve map of `τ̃ = sphereTauHom` (the same `homL` as in the Γ-level zigzag);
* `isCGWH_nDGL`, **`isProper_nDGL`** (generic `Proper.isProper_rigN` with `dglBlock`,
  `dglGroupConds.hep`).
-/

open CategoryTheory StableAdams.SimplicialSpaceRealization

namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

open GradedPermCat

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The actual rigid nerve of `(D, GL)` as a simplicial complex scheme. -/
noncomputable abbrev nDGL : SimplicialObject (Over SpecC) := (rigL fixedDGL goodFactors_DGL J S).obj

/-- The rigid nerve map of `τ̃`. -/
noncomputable abbrev tauNerve : nEN J S ⟶ nDGL J S :=
  (homL goodFactors_EN goodFactors_DGL (sphereTauHom (B := specC)) J S).hom

attribute [local semireducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag in
/-- **The actual analytic rigid nerve of `(D, GL)` is a CGWH simplicial space.** -/
theorem isCGWH_nDGL : IsCGWHSimplicial (anSO (nDGL J S)) where
  cg s := by
    obtain ⟨h1, h2⟩ := lcT2_nerve (P := PDGL) J S s
    exact @uCG_of_locallyCompact ((anSO (nDGL J S)).obj s) _ h1 h2
  wh s := by
    obtain ⟨-, h2⟩ := lcT2_nerve (P := PDGL) J S s
    exact @StableAdams.ArithmeticFractureSquare.CWHEP.isWeakHausdorff_of_t2 ((anSO (nDGL J S)).obj s) _ h2

/-- **The actual analytic rigid nerve of `(D, GL)` is proper.** -/
theorem isProper_nDGL : IsProperSimplicialSpace (anSO (nDGL J S)) := by
  have B : BlockPres fixedDGL := dglBlock
  have hep : ∀ i, PointHEP.{0} (fixedDGL.GP i) 1 := dglGroupConds.hep
  have hc : IsCGWHSimplicial (anSO (fixedDGL.rigN J S)) := isCGWH_nDGL J S
  have h1 : ∀ i s, LocallyCompactSpace (fixedDGL.XP i s) := inferInstance
  have h2 : ∀ i s, T2Space (fixedDGL.XP i s) := inferInstance
  have h3 : ∀ i, LocallyCompactSpace (fixedDGL.GP i) := inferInstance
  have h4 : ∀ i, T2Space (fixedDGL.GP i) := inferInstance
  exact @Proper.isProper_rigN fixedDGL h1 h2 h3 h4 B hep n J S hc

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
