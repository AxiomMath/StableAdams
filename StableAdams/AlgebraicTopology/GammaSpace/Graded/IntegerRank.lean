module

public import StableAdams.AlgebraicTopology.GammaSpace.Graded.CoefficientRank
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral rank of the ordered integer coefficient spectrum

The same-universe coefficient equivalence gives integral stable rank. The
literal vertex associated to a grading vector has its original nonbasepoint
coordinate as rank, so a rank-one vertex has no nonzero integer relation.
-/

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.SuspensionSpectrumHomEquiv
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalIntegerRank
open SegalIntegralGrading SegalCoefficientComponents SegalCoefficientRank

/-- Integral rank on the actual ordered stable integer coefficient spectrum. -/
def integerRank : integerGamma.{u}.nabla.stableHomotopyGroup 0 ≃+ ℤ :=
  (coefficientAddEquiv (ULift.{u} ℤ)).symm.trans (AddEquiv.ulift (α := ℤ))

/-- A literal coefficient vertex has its integer coefficient as rank. -/
theorem integerRank_coefficient (n : ℤ) :
    integerRank.{u} (coefficientClass (ULift.{u} ℤ) (ULift.up n)) = n := by
  change ((coefficientAddEquiv (ULift.{u} ℤ)).symm
    ((coefficientAddEquiv (ULift.{u} ℤ)) (ULift.up n))).down = n
  rw [AddEquiv.symm_apply_apply]

/-- The cast grade vector on one nonbasepoint is the corresponding single coefficient vector. -/
theorem integerVec_single (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec 1) :
    integerVec.{u} I = single (ULift.up (I.1 1 : ℤ) : ULift.{u} ℤ) := by
  apply vec_one_ext
  rw [single_one]
  rfl

/-- The actual zero-space integer grade vertex is the literal coefficient vertex. -/
theorem integerVertex_coefficient (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec 1) :
    integerVertex.{u} I =
      coefficientVertex (ULift.{u} ℤ) (ULift.up (I.1 1 : ℤ)) :=
  congrArg (((integerGamma.{u}.nablaZeroIso.inv).app (op ⦋0⦌)).toFun)
    (integerVec_single I)

/-- Stable rank of the actual integer grade vertex is the original integral coordinate. -/
theorem integerRank_vertex (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec 1) :
    integerRank.{u} (vertexStable integerGamma.{u}.nabla (integerVertex.{u} I)) =
      (I.1 1 : ℤ) := by
  rw [integerVertex_coefficient]
  exact integerRank_coefficient _

/-- The original graded spectrum carries its actual integral rank homomorphism. -/
def gradingRank (G : GradedGamma.{u}) : G.E.nabla.stableHomotopyGroup 0 →+ ℤ :=
  integerRank.toAddMonoidHom.comp (stableHomotopyGroupMap (integerGradeSpectrum G) 0).hom

/-- Graded spectrum maps preserve the actual integral rank homomorphism. -/
theorem gradingRank_natural {G G' : GradedGamma.{u}} (φ : GradedHom G G') :
    (gradingRank G').comp (stableHomotopyGroupMap (GammaSpace.nablaMap φ.f) 0).hom = gradingRank G := by
  have h := congrArg (fun m => stableHomotopyGroupMap m 0)
    (integerGradeSpectrum_natural φ)
  rw [stableHomotopyGroupMap_comp] at h
  ext a
  exact congrArg integerRank (ConcreteCategory.congr_hom h a)

/-- A vertex of the actual grading fibre has its specified integral rank. -/
theorem gradingRank_fibre (G : GradedGamma.{u}) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec 1)
    (x : (G.fiber 1 I).obj (op ⦋0⦌)) :
    gradingRank G (vertexStable G.E.nabla
      (((G.E.nablaZeroIso.inv).app (op ⦋0⦌)).toFun x.1)) = (I.1 1 : ℤ) := by
  change integerRank (stableHomotopyGroupMap (integerGradeSpectrum G) 0 _) = _
  rw [integerGradeSpectrum_stable_vertex, integerRank_vertex]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalIntegerRank
