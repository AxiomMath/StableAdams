module

public import StableAdams.Topology.Homotopy.Pointed.SmashHomotopyEquiv
public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.SmashOfLines
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.GLActionOnMappingCone
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `E → 𝕊` coordinate comparison is a homotopy equivalence

* `c1`, `c1inv`: the rank-one comparison `M(ℂ ∖ 0 ↪ ℂ) → ℂ ∪ {∞}` (`mcToCS 0`) and its pointed homotopy inverse;
* **`eToCS`**, **`eToCS_he`**: `⋀_{j ≤ m} M(ℂ ∖ 0 ↪ ℂ) → ℂ^{m+1} ∪ {∞}`, the smash of `c1` followed
  by `smCSHomeo`, is a homotopy equivalence; `eToCS_smashOf` gives its formula.
-/

noncomputable section

open Topology OnePoint StableAdams.SimplicialSpaceRealization StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction unitInterval Matrix

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

/-- The rank-one comparison `M(ℂ ∖ 0 ↪ ℂ) → ℂ ∪ {∞}`. -/
def c1 : C(MCone (punctIncl 1), CS (Fin 1)) where
  toFun := mcToCS 0
  continuous_toFun := (eucCS 0).continuous.comp (dToS.continuous.comp (punctMCHomeo 1).continuous)

/-- Its homotopy inverse. -/
def c1inv : C(CS (Fin 1), MCone (punctIncl 1)) :=
  ((punctMCHomeo 1).symm : C(MC (EuclideanSpace ℂ (Fin 1)), MCone (punctIncl 1))).comp
    ((⟨gFun, continuous_gFun⟩ : C(SphE (EuclideanSpace ℂ (Fin 1)), MC (EuclideanSpace ℂ (Fin 1)))).comp
      (((stHomeo (E := EuclideanSpace ℂ (Fin 1))) : C(OnePoint (EuclideanSpace ℂ (Fin 1)), SphE _)).comp
        ((eucCS 0).symm : C(CS (Fin 1), _))))

theorem c1_base : c1 (mcBase : MCone (punctIncl 1)) = ∞ := mcToCS_base 0

theorem c1inv_base : c1inv (∞ : CS (Fin 1)) = mcBase := by
  change (punctMCHomeo 1).symm (gFun northP) = _
  rw [show (northP : SphE (EuclideanSpace ℂ (Fin 1))) = ⟨((0 : EuclideanSpace ℂ (Fin 1)), 1), by simp⟩ from rfl,
    gFun_north]
  rfl

theorem c1_c1inv (y : CS (Fin 1)) : c1 (c1inv y) = y := by
  change eucCS 0 ((stHomeo (E := EuclideanSpace ℂ (Fin 1))).symm (phiMC ((punctMCHomeo 1)
    ((punctMCHomeo 1).symm (gFun (stHomeo ((eucCS 0).symm y))))))) = y
  rw [Homeomorph.apply_symm_apply, phiMC_gFun, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]

/-- The pointed homotopy `c1inv ∘ c1 ≃ id`. -/
def c1H : C(MCone (punctIncl 1) × I, MCone (punctIncl 1)) where
  toFun p := (punctMCHomeo 1).symm (hMC (punctMCHomeo 1 p.1, σ p.2))
  continuous_toFun := (punctMCHomeo 1).symm.continuous.comp (continuous_hMC.comp
    (((punctMCHomeo 1).continuous.comp continuous_fst).prodMk (continuous_symm.comp continuous_snd)))

theorem c1H_base (t : I) : c1H ((mcBase : MCone (punctIncl 1)), t) = mcBase := rfl

theorem c1H_zero (x : MCone (punctIncl 1)) : c1H (x, 0) = c1inv (c1 x) := by
  change (punctMCHomeo 1).symm (hMC (punctMCHomeo 1 x, σ 0)) =
    (punctMCHomeo 1).symm (gFun (stHomeo ((eucCS 0).symm (eucCS 0 ((stHomeo (E := EuclideanSpace ℂ (Fin 1))).symm
      (phiMC (punctMCHomeo 1 x)))))))
  rw [symm_zero, hMC_one, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]

theorem c1H_one (x : MCone (punctIncl 1)) : c1H (x, 1) = x := by
  change (punctMCHomeo 1).symm (hMC (punctMCHomeo 1 x, σ 1)) = x
  rw [symm_one, hMC_zero, Homeomorph.symm_apply_apply]

variable (m : ℕ)

/-- **The `E → 𝕊` coordinate comparison** `⋀_{j ≤ m} M(ℂ ∖ 0 ↪ ℂ) → ℂ^{m+1} ∪ {∞}`. -/
def eToCS : C(MSmash (eFam m), CS (Fin (m + 1))) :=
  ((smCSHomeo m : SmCS m ≃ₜ CS (Fin (m + 1))) : C(SmCS m, CS (Fin (m + 1)))).comp
    (smashMap (fun _ => c1) fun _ => c1_base)

theorem eToCS_smashOf (x : Fin (m + 1) → MCone (punctIncl 1)) :
    eToCS m (smashOf x) = opMap fun j => c1 (x j) := by
  change smCSHomeo m (smashMap (fun _ => c1) (fun _ => c1_base) (smashOf x)) = _
  rw [smashMap_smashOf, smCSHomeo_apply, smToCS_smashOf]

/-- The smash of the rank-one comparisons is a homotopy equivalence. -/
def smC1HE : ContinuousMap.HomotopyEquiv (MSmash (eFam m)) (SmCS m) :=
  smashHE (fun _ => c1) (fun _ => c1_base) (fun _ => c1inv) (fun _ => c1inv_base)
    (fun _ => c1H) (fun _ => c1H_base) (fun _ => c1H_zero) (fun _ => c1H_one)
    (fun _ => ContinuousMap.fst) (fun _ _ => rfl) (fun _ y => (c1_c1inv y).symm) (fun _ _ => rfl)

/-- **`eToCS` is a homotopy equivalence.** -/
def eToCS_he : ContinuousMap.HomotopyEquiv (MSmash (eFam m)) (CS (Fin (m + 1))) :=
  (smC1HE m).trans (smCSHomeo m).toHomotopyEquiv

theorem eToCS_he_toFun : (eToCS_he m).toFun = eToCS m := rfl

/-! ### The transpose -/

theorem trU_coe {k : ℕ} (M : MatrixUnits k) : ((trU M : MatGL (Fin k)) : Matrix (Fin k) (Fin k) ℂ) = Matrix.transpose (M : Matrix (Fin k) (Fin k) ℂ) := rfl

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
