module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.StereographicComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.MappingConeSphere
public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.CompactifiedRepresentation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `𝒟 → 𝕊` comparison on the actual realized coordinates

* **`xrToCS m : C(dglBlock.Xr (m + 1), CS (Fin (m + 1)))`**: the actual realized `𝒟`-coordinate
  `Q_k(anSO 𝒟^{m+1})` to the compactified `ℂ^{m+1} ∪ {∞}` of the sphere model, through `xrDGLHomeo`, `dToS` and
  the coordinate identification `EuclideanSpace ℂ (Fin (m + 1)) ≃ₜ (Fin (m + 1) → ℂ)`;
* `xrToCS_he`: it is a homotopy equivalence; `xrToCS_ptR`: it sends the realized basepoint to `∞`.
-/

noncomputable section

open Topology StableAdams.SimplicialSpaceRealization OnePoint StableAdams.ConnectiveComplexKTheory

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

open StableAdams.AlgebraicPermutativeCategories

/-- The coordinate identification `ℂ^{m+1} ∪ {∞}` (Euclidean) `≃ₜ CS (Fin (m + 1))`. -/
def eucCS (m : ℕ) : OnePoint (EuclideanSpace ℂ (Fin (m + 1))) ≃ₜ CS (Fin (m + 1)) :=
  (EuclideanSpace.equiv (Fin (m + 1)) ℂ).toHomeomorph.onePointCongr

/-- **The `𝒟 → 𝕊` comparison on the actual realized coordinate**
`dglBlock.Xr (m + 1) → CS (Fin (m + 1)) = ℂ^{m+1} ∪ {∞}`. -/
def xrToCS (m : ℕ) : C(dglBlock.Xr (m + 1), CS (Fin (m + 1))) where
  toFun x := eucCS m (dToS (xrDGLHomeo m x))
  continuous_toFun := (eucCS m).continuous.comp (dToS.continuous.comp (xrDGLHomeo m).continuous)

/-- **`xrToCS` is a homotopy equivalence** `dglBlock.Xr (m + 1) ≃ₕ ℂ^{m+1} ∪ {∞}`. -/
def xrToCS_he (m : ℕ) : ContinuousMap.HomotopyEquiv (dglBlock.Xr (m + 1)) (CS (Fin (m + 1))) :=
  (xrDGLHomeo m).toHomotopyEquiv.trans (dToS_he.trans (eucCS m).toHomotopyEquiv)

theorem xrToCS_he_toFun (m : ℕ) : (xrToCS_he m).toFun = xrToCS m := by
  ext x
  change eucCS m ((stHomeo (E := EuclideanSpace ℂ (Fin (m + 1)))).symm (phiMC (xrDGLHomeo m x))) =
    eucCS m (dToS (xrDGLHomeo m x))
  rfl

/-- The realized basepoint goes to `∞`. -/
theorem xrToCS_ptR (m : ℕ) : xrToCS m (dglBlock.ptR (m + 1)) = ∞ := by
  have h : xrDGLHomeo m (dglBlock.ptR (m + 1)) = (mcBase : MC (EuclideanSpace ℂ (Fin (m + 1)))) := by
    change punctMCHomeo (m + 1) (smashOneHomeo (mcBase : MCone (punctIncl (m + 1)))
      (dglBlock.toMSmash (m + 1) (dglBlock.ptR (m + 1)))) = mcBase
    rw [StableAdams.AlgebraicPermutativeCategories.BlockPres.toMSmash_ptR]
    rfl
  change eucCS m (dToS (xrDGLHomeo m (dglBlock.ptR (m + 1)))) = ∞
  rw [h, dToS_base]
  rfl

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
