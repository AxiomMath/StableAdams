module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.GLAction
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.GLActionOnMappingCone
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized `h_D` in the mapping-cone coordinate

* **`dXr_eq_coneSph_xrMC`**: the actual realized `h_D = dXr : |D^{m+1}(ℂ)^{an}| → (ℂ^{m+1})⁺` is the cone-to-sphere
  map after the mapping-cone coordinate `xrMC`; with `xrMC_actR` the realized
  `GL_{m+1}` action is the linear cone map `mcLin`.
-/

open Topology Filter unitInterval CompactCoherentification StableAdams.AlgebraicPermutativeCategories
open CategoryTheory AlgebraicGeometry GradedPermCat StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
open StableAdams.SimplicialSpaceRealization (MCone mcBase mcU mcA mcMk)

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

/-- **The realized `h_D` is the cone-to-sphere map in the mapping-cone coordinate.** -/
theorem dXr_eq_coneSph_xrMC (m : ℕ) (x : dglBlock.Xr (m + 1)) :
    dXr m x = coneSph (n := m + 1) (xrMC m x) := by
  obtain ⟨s, t, y, rfl⟩ := BlockPres.common1 (B := dglBlock) x
  rw [xrMC_mkR]
  exact dSph_mk s y t

end StableAdams.ArithmeticFractureSquare.Coherent
