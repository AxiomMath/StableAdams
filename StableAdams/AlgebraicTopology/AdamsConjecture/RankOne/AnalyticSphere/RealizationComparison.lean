module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.SingularDiagonalMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.TopologicalSpherePower
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.RigidNerve.Proper
import StableAdams.Topology.CWComplex.Attachment.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.AnalyticInclusion
import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.Collars
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.WellPointedMonoidBar
import StableAdams.Topology.Category.CGWH.Pointed.Collapse
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The May comparison on every positive raw analytic sphere

The literal analytic simplicial sphere has clopen degeneracy ranges. Its
diagonal singular set therefore compares by a weak equivalence to the
singular set of its compactly generated realization, naturally for powers.
-/

open CategoryTheory Simplicial Opposite Topology Set
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.Proper
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneReal
open StableAdams.SimplicialSpaceRealization StableAdams.SimplicialSpaceRealization.BarLatch StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.RankOneFiberDegree

/-- Each literal positive analytic sphere is levelwise CGWH. -/
theorem positiveAnalyticSphere_isCGWH (m : ℕ) : IsCGWHSimplicial (sphTop (m + 1)) where
  cg s := by
    change UCompactlyGeneratedSpace (fixedSN.XP (m + 1) s)
    have : IsGeneratedBy StableAdams.ArithmeticFractureSquare.CompactTest.tests.{0} (fixedSN.XP (m + 1) s) :=
      StableAdams.ArithmeticFractureSquare.CompactTest.isGeneratedBy_of_locallyCompact _
    exact StableAdams.SectionedFibrationClassification.PtCGWH.ucg_of_isGeneratedBy _
  wh s := by
    change WH (fixedSN.XP (m + 1) s)
    exact @StableAdams.ArithmeticFractureSquare.CWHEP.isWeakHausdorff_of_t2 (fixedSN.XP (m + 1) s) _ inferInstance

/-- The latching union of degeneracy images is clopen in each degree. -/
theorem positiveAnalyticSphere_degenUnion_clopen (m n : ℕ) :
    IsClopen (degenUnion (sphTop (m + 1)) n) := by
  cases n with
  | zero =>
      rw [StableAdams.SimplicialSpaceRealization.degenUnion_zero]
      exact isClopen_empty
  | succ n =>
      rw [StableAdams.SimplicialSpaceRealization.degenUnion_succ]
      exact isClopen_iUnion_of_finite fun j => isClopen_range_opAn snBlock (i := m + 1) j

/-- The standard proper realization comparison applies in every positive rank. -/
theorem positiveAnalyticSphere_isProper (m : ℕ) : IsProperSimplicialSpace (sphTop (m + 1)) :=
  isProper_of_isClosedHEP_degenUnion (positiveAnalyticSphere_isCGWH m) fun n =>
    (SuspensionSmash.ndrOfIsClopen (positiveAnalyticSphere_degenUnion_clopen m n)).isClosedHEP

/-- May's map to the geometric singular sphere, including the kification comparison. -/
def positiveAnalyticSphereMayComparison (m : ℕ) :
    diagSing (sphTop (m + 1)) ⟶ TopCat.toSSet.obj (TopCat.of (Qk (sphTop (m + 1)))) :=
  diagonalMayLeg (sphTop (m + 1)) ≫ (singKifyIso (TopCat.of (Q (sphTop (m + 1))))).inv

/-- The diagonal-to-geometric map is a weak equivalence. -/
theorem positiveAnalyticSphereMayComparison_weak (m : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (positiveAnalyticSphereMayComparison m) := by
  unfold positiveAnalyticSphereMayComparison diagonalMayLeg
  exact (weq_mayLeg _ (isWeak_qZ (positiveAnalyticSphere_isCGWH m)
    (positiveAnalyticSphere_isProper m))).comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)

/-- The raw simplicial analytic power and the realized power give a strict square. -/
theorem positiveAnalyticSphereMayComparison_power (m q : ℕ) :
    diagSingMap (powTopSK q (m + 1)) ≫ positiveAnalyticSphereMayComparison m =
      positiveAnalyticSphereMayComparison m ≫
        TopCat.toSSet.map (TopCat.ofHom (kmap (powTopSK q (m + 1)))) := by
  unfold positiveAnalyticSphereMayComparison
  rw [← Category.assoc, diagonalMayLeg_natural, Category.assoc, kifyInv_sqT]
  exact (Category.assoc _ _ _).symm

end StableAdams.RankOneFiberDegree
