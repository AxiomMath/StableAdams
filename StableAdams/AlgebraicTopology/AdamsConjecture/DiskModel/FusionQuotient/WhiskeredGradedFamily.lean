module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.WhiskeredQuotient
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ParameterResolution.ConeProductHom
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLCoordinates
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The graded family of the face-fusion object

* `XZ`, `topXZ`, `ptZ`: grade `0` is a point, grade `M + 1` is the whiskered object `ZW M`;
* `phiZ`, `continuous_phiZ`: the identification `glPtMulEquiv` of the realized `(𝒟, GL)` labels
  `dDGL.G (M + 1)` with `GL_{M+1}(ℂ)`, as a continuous homomorphism.
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite StableAdams.SectionedFibrationClassification Topology Set
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
open GradedPermCat

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

/-- The graded family: a point in grade `0`, the whiskered object `ZW M` in grade `M + 1`. -/
def XZ : ℕ → Type
  | 0 => PUnit
  | M + 1 => ZW M

instance topXZ : ∀ i, TopologicalSpace (XZ i)
  | 0 => inferInstanceAs (TopologicalSpace PUnit)
  | M + 1 => inferInstanceAs (TopologicalSpace (ZW M))

/-- The basepoints. -/
def ptZ : ∀ i, XZ i
  | 0 => PUnit.unit
  | M + 1 => ptW M

instance subsingleton_XZ_zero : Subsingleton (XZ 0) := inferInstanceAs (Subsingleton PUnit)

/-- The label identification `dDGL.G (M + 1) ≃* GL_{M+1}(ℂ)` as a homomorphism (`glPtMulEquiv`). -/
def phiZ (M : ℕ) : dDGL.G (M + 1) →* GL (Fin (M + 1)) ℂ := (glPtMulEquiv (M + 1)).toMonoidHom

theorem continuous_phiZ (M : ℕ) : Continuous (phiZ M) := StableAdams.ArithmeticFractureSquare.DiskSphere.continuous_glPtMulEquiv (M + 1)

end StableAdams.ArithmeticFractureSquare.Coherent
