module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.RankCoordinates
public import StableAdams.AlgebraicTopology.GammaSpace.Graded.RankZeroExact
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.DegreeOneExtension
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual rank-zero Adams cylinder extension

The Adams-difference cokernel, the cylinder rank kernel and the fixed rank kernel
form a short exact sequence under the literal positive boundary.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.SuspensionSpectrumHomEquiv StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerBoundary
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open RankOneFractureZero SegalIntegralGrading SegalIntegerRank SegalInterval SegalRankSplitting

variable {D : GammaSpace.{1}} (g : D ⟶ D) (j : D ⟶ integerGamma.{1})
local notation "fg" => GammaSpace.nablaMap g
local notation "C" => parallelCylinder (𝟙 D.nabla) fg
local notation "b" => fixedPositiveBoundary D.nabla fg
local notation "i" => cylinderCokernelInclusion D.nabla fg 1
local notation "A" => D.nabla.stableHomotopyGroup 1 ⧸ (stableDifference D.nabla fg 1).range
local notation "rf" => segalRankOneFixedRank g j
local notation "rc" => segalRankOneCylinderRank g j

/-- Actual cylinder rank is fixed rank composed with the actual positive boundary. -/
theorem segalRankOneCylinderRank_factor : rc = (rf).comp b := rfl

/-- The actual positive boundary restricted to the cylinder and fixed rank kernels. -/
def segalRankOneRankZeroBoundary : (rc).ker →+ (rf).ker :=
  rankKernelBoundary b rf

/-- The restricted boundary has the same literal stable value. -/
theorem segalRankOneRankZeroBoundary_val (x : (rc).ker) :
    (segalRankOneRankZeroBoundary g j x).val = b x.val := rfl

/-- Every actual rank-zero fixed class has an actual rank-zero cylinder lift. -/
theorem segalRankOneRankZeroBoundary_surjective :
    Function.Surjective (segalRankOneRankZeroBoundary g j) :=
  rankKernelBoundary_surjective b rf (fixedPositiveBoundary_surjective D.nabla fg)

/-- The actual Adams-difference cokernel included in the cylinder rank kernel. -/
def segalRankOneRankZeroInclusion : A →+ (rc).ker :=
  rankKernelInclusion b rf i (cylinderCokernelInclusion_exact D.nabla fg)

/-- The rank-zero inclusion keeps the actual cokernel inclusion. -/
theorem segalRankOneRankZeroInclusion_val (a : A) :
    (segalRankOneRankZeroInclusion g j a).val = i a := rfl

/-- The actual cokernel embeds in the cylinder rank kernel. -/
theorem segalRankOneRankZeroInclusion_injective :
    Function.Injective (segalRankOneRankZeroInclusion g j) :=
  rankKernelInclusion_injective b rf i (cylinderCokernelInclusion_exact D.nabla fg)
    (cylinderCokernelInclusion_injective D.nabla fg 1)

/-- Rank restriction preserves exactness of the actual cylinder extension. -/
theorem segalRankOneRankZero_exact :
    Function.Exact (segalRankOneRankZeroInclusion g j) (segalRankOneRankZeroBoundary g j) :=
  rankKernel_exact b rf i (cylinderCokernelInclusion_exact D.nabla fg)

/-- Vanishing of cylinder rank zero retains both the Adams cokernel and fixed rank zero. -/
theorem segalRankOneRankZero_subsingleton_iff :
    Subsingleton (rc).ker ↔
      Function.Surjective (stableDifference D.nabla fg 1) ∧ Subsingleton (rf).ker := by
  constructor
  · intro hs
    let := hs
    have ha : Subsingleton A := ⟨fun x y =>
      segalRankOneRankZeroInclusion_injective g j (Subsingleton.elim _ _)⟩
    refine ⟨?_, ⟨fun x y => ?_⟩⟩
    · have ht := QuotientAddGroup.subsingleton_iff.mp ha
      exact AddMonoidHom.range_eq_top.mp ht
    · obtain ⟨a, rfl⟩ := segalRankOneRankZeroBoundary_surjective g j x
      obtain ⟨c, rfl⟩ := segalRankOneRankZeroBoundary_surjective g j y
      exact congrArg (segalRankOneRankZeroBoundary g j) (Subsingleton.elim a c)
  · rintro ⟨hd, hf⟩
    have ha : Subsingleton A := QuotientAddGroup.subsingleton_iff.mpr
      (AddMonoidHom.range_eq_top.mpr hd)
    let := ha
    let := hf
    refine ⟨fun x y => ?_⟩
    have hz : segalRankOneRankZeroBoundary g j (x - y) = 0 := Subsingleton.elim _ _
    obtain ⟨a, ha'⟩ := (segalRankOneRankZero_exact g j (x - y)).mp hz
    have haz : a = 0 := Subsingleton.elim _ _
    rw [haz, map_zero] at ha'
    exact sub_eq_zero.mp ha'.symm

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
