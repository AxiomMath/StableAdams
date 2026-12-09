module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.GLAction
public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.GradedSphere
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `(D, GL)` factors against the spheres `𝕊^i`, in every rank

* `sphD i : |Dⁱ(ℂ)^{an}| → 𝕊^i` (`SphT i`): the point in rank zero, `dXr` (`h_D`) in positive rank;
* `glG i : GL_i(ℂ)^{an} →* GL_i(ℂ)`, `g ↦ (M_gᵀ)⁻¹` (trivial in rank zero);
* **`sphD_actR`**: `sphD` intertwines the realized action `actR` with `sphGL` (`x · a = a⁻¹ x`) through
  `glG`, in every rank; `sphD_ptR`: basepoint to basepoint;
* **`sphDHE`**: `sphD i` is a homotopy equivalence for every `i` (`sphDHE_toFun`).

These are the factors of the D-side map of rigid action categories into `rigidGL`.
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory ContinuousMap StableAdams.PolarDeformationRetraction

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

/-- **The factor map** `|Dⁱ(ℂ)^{an}| → 𝕊^i` of the `(D, GL)` system into the sphere: the point in rank zero,
`dXr` (`h_D`) in positive rank. -/
def sphD : ∀ i, C(dglBlock.Xr i, SphT i)
  | 0 => ContinuousMap.const _ PUnit.unit
  | m + 1 => dXr m

/-- The analytic labels `GL_i(ℂ)^{an} → GL_i(ℂ)`, `g ↦ (M_gᵀ)⁻¹` (trivial in rank zero). -/
def glG : ∀ i, PDGL.GP i →* MatrixUnits i
  | 0 => 1
  | m + 1 => (glTI (m + 1)).toMonoidHom.comp (glPtMulEquiv (m + 1)).toMonoidHom

/-- **`sphD` intertwines the realized `GL_i` action with `sphGL`** (`x · a = a⁻¹ x`), all ranks. -/
theorem sphD_actR : ∀ i (x : dglBlock.Xr i) (g : PDGL.GP i),
    sphD i (dglBlock.actR i x g) = (sphGL i).act (sphD i x) (glG i g)
  | 0, _, _ => rfl
  | m + 1, x, g => by
    have h := congrArg Subtype.val (dSphX_actR m x g)
    exact h

theorem sphD_ptR : ∀ i, sphD i (dglBlock.ptR i) = sphBase i
  | 0 => rfl
  | m + 1 => dXr_ptR m


/-- **`sphD i` is a homotopy equivalence** `|Dⁱ(ℂ)^{an}| ≃ₕ 𝕊^i` for every rank (a homeomorphism of points in rank
zero; `dXrHE` in positive rank). -/
def sphDHE : ∀ i, ContinuousMap.HomotopyEquiv (dglBlock.Xr i) (SphT i)
  | 0 =>
    haveI : Subsingleton (dglBlock.Xr 0) := dglBlock.subsingleton_Xr_zero
    haveI : Subsingleton (SphT 0) := inferInstanceAs (Subsingleton PUnit)
    (homeoOfSubsingleton (dglBlock.ptR 0) PUnit.unit).toHomotopyEquiv
  | m + 1 => dXrHE m

theorem sphDHE_toFun : ∀ i (x : dglBlock.Xr i), (sphDHE i).toFun x = sphD i x
  | 0, _ => rfl
  | _ + 1, _ => rfl

end StableAdams.ArithmeticFractureSquare.DiskSphere
