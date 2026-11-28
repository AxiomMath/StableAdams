module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.ZigzagToDGL
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.Functoriality
public import StableAdams.Analysis.Matrix.PolarDecomposition.DeformationRetractionDefs
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.GLPoints
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The label homomorphism `P(N_n) → GL_n(ℂ)`

* `nPtToGL`, `nPtHom`: the group homomorphism `P(N_n) → P(G_n) ≅ GL_n(ℂ)` induced by the monoid map
  `monoInc`, continuous (`continuous_nPtHom`);
* `fGAn_sphereTauHom`: `nPtToGL` is literally the label map of the zigzag leg `sphereTauHom`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification
  StableAdams.PolarDeformationRetraction Matrix

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable (m : ℕ)

/-! ### `P(N_n) → GL_n(ℂ)` through `monoInc` -/

variable (n : ℕ)

/-- `Pt(N_n) →* Pt(G_n)`, the point map of the monoid homomorphism `monoInc`. -/
def nPtToGL : Pt (NStr SpecC n) →* Pt (glStr SpecC n) where
  toFun x := (ptHomEquiv (GLn SpecC n)).symm (ptHomEquiv (NOver SpecC n) x ≫ monoInc)
  map_one' := by
    apply (ptHomEquiv (GLn SpecC n)).injective
    rw [Equiv.apply_symm_apply, ptHomEquiv_one, ptHomEquiv_one]
    exact MonObj.one_comp _
  map_mul' x y := by
    apply (ptHomEquiv (GLn SpecC n)).injective
    rw [Equiv.apply_symm_apply, ptHomEquiv_mul, ptHomEquiv_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact MonObj.mul_comp _ _ _

theorem nPtToGL_val (x : Pt (NStr SpecC n)) : (nPtToGL n x).1 = x.1 ≫ monoInc.left := rfl

/-- **`P(N_n) →* GL_n(ℂ)`**. -/
def nPtHom : Pt (NStr SpecC n) →* MatrixUnits n := (glPtMulEquiv n).toMonoidHom.comp (nPtToGL n)

theorem continuous_nPtHom : Continuous (nPtHom n) :=
  (continuous_glPtMulEquiv n).comp (continuous_Pt_map _ _ monoInc.left (Over.w monoInc))

/-- **`nPtToGL` is the label map of the zigzag leg `sphereTauHom`.** -/
theorem fGAn_sphereTauHom (m : ℕ) (x : GradedPermCat.GP PEN (m + 1)) :
    (GradedPermCat.fGAn (sphereTauHom SpecC) x : GradedPermCat.GP PDGL (m + 1)) = nPtToGL (m + 1) x := rfl

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
