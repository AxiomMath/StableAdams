module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Orbit maps are weak equivalences (`rigid-fiber-orbit-weak-equivalences`, part 3)

* `phiP p = ρ_b ∘ α_p : G → Q_b`; the orbit theorem is proved in OrbitFactor.lean by the retained per-coordinate
  route.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]
  {H : RigidHyp Yf E} {b : Bse E}

variable (p : PFib H b)

/-- `ρ_b ∘ α_p`. -/
abbrev phiP : C(GK Yf, QFib Yf b) := (rhoB H b).comp (alphaP H p)

end StableAdams.ConnectiveComplexKTheory.Principalization
