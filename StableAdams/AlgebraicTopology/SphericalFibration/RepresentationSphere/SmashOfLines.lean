module

public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.OnePointCoordinates
public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.CompactifiedRepresentation
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.FiniteSmashProduct
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The smash of compactified lines is the compactified space

* **`smCSHomeo`**: `⋀_{j ≤ m} (ℂ ∪ {∞}) ≃ₜ ℂ^{m+1} ∪ {∞}` (`k`-smash of `CS (Fin 1)`), `smashOf w ↦ opMap w`.
-/

noncomputable section

open Topology OnePoint StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable (m : ℕ)

/-- The `k`-smash of `m + 1` compactified lines. -/
abbrev SmCS : Type := StableAdams.SimplicialSpaceRealization.KSmash (fun _ : Fin (m + 1) => CS (Fin 1)) fun _ => (∞ : CS (Fin 1))

instance genPiCS : IsGeneratedBy tests.{0} (Fin (m + 1) → CS (Fin 1)) := isGeneratedBy_of_locallyCompact _

/-- `⋀ (ℂ ∪ {∞}) → ℂ^{m+1} ∪ {∞}`. -/
def smToCS : C(SmCS m, CS (Fin (m + 1))) where
  toFun := Quot.lift (fun p => opMap (WithGeneratedByTopology.equiv p)) fun p q h => by
    obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := h
    rw [opMap_of_eq hj, opMap_of_eq hk]
  continuous_toFun := continuous_quot_lift _ (continuous_opMap.comp WithGeneratedByTopology.continuous_equiv)

theorem smToCS_smashOf (w : Fin (m + 1) → CS (Fin 1)) : smToCS m (smashOf w) = opMap w := by
  change opMap (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv.symm w)) = _
  rw [Equiv.apply_symm_apply]

theorem smToCS_injective : Function.Injective (smToCS m) := by
  intro a b hab
  obtain ⟨w, rfl⟩ := smashOf_surjective a
  obtain ⟨w', rfl⟩ := smashOf_surjective b
  rw [smToCS_smashOf, smToCS_smashOf] at hab
  rw [smashOf_eq_iff]
  by_cases hw : ∀ j, w j ≠ ∞
  · by_cases hw' : ∀ j, w' j ≠ ∞
    · left
      rw [opMap_of_ne hw, opMap_of_ne hw'] at hab
      have he := OnePoint.coe_injective hab
      funext j
      obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 (hw j)
      obtain ⟨v', hv'⟩ := OnePoint.ne_infty_iff_exists.1 (hw' j)
      have hj := congrFun he j
      rw [← hv, ← hv'] at hj ⊢
      change v 0 = v' 0 at hj
      congr 1
      funext i
      rw [Subsingleton.elim i 0]; exact hj
    · push Not at hw'
      obtain ⟨j, hj⟩ := hw'
      rw [opMap_of_ne hw, opMap_of_eq hj] at hab
      exact absurd hab (coe_ne_infty _)
  · push Not at hw
    obtain ⟨j, hj⟩ := hw
    right
    refine ⟨⟨j, hj⟩, ?_⟩
    by_contra hcon
    push Not at hcon
    rw [opMap_of_eq hj, opMap_of_ne hcon] at hab
    exact absurd hab.symm (coe_ne_infty _)

theorem smToCS_surjective : Function.Surjective (smToCS m) := by
  intro x
  induction x using OnePoint.rec with
  | infty => exact ⟨smashOf fun _ => (∞ : CS (Fin 1)), by rw [smToCS_smashOf, opMap_of_eq (j := 0) rfl]⟩
  | coe v =>
    refine ⟨smashOf fun j => ((fun _ => v j : Fin 1 → ℂ) : CS (Fin 1)), ?_⟩
    rw [smToCS_smashOf, opMap_coe]

instance compactSmCS : CompactSpace (SmCS m) := by
  have : CompactSpace (kify.{0} (Fin (m + 1) → CS (Fin 1))) :=
    (IsGeneratedBy.homeomorph (X := tests.{0}) (Y := Fin (m + 1) → CS (Fin 1))).symm.compactSpace
  exact Quot.compactSpace

/-- **`⋀_{j ≤ m} (ℂ ∪ {∞}) ≃ₜ ℂ^{m+1} ∪ {∞}`.** -/
def smCSHomeo : SmCS m ≃ₜ CS (Fin (m + 1)) :=
  (smToCS m).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (smToCS m) ⟨smToCS_injective m, smToCS_surjective m⟩)

theorem smCSHomeo_apply (z : SmCS m) : smCSHomeo m z = smToCS m z := rfl

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
