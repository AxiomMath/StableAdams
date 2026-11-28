module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Pointed sets without higher supports

`Higher A a₀` is the type of pointed subsets of `A` with at least two non-basepoint elements. For a
finite pointed set `A` with at most two elements it is empty (`higher_isEmpty`), so a hypothesis
quantified over `Higher A a₀` is vacuous there.
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.FixedSmashData StableAdams.SectionedFibrationClassification.KBar Topology
  StableAdams.SectionedFibrationClassification.RigidSubset

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] {a₀ : A} {I : NatGrade A a₀}

/-! ### Degrees -/

/-- **No higher supports** on a pointed set with at most two elements. -/
theorem higher_isEmpty [Fintype A] (hA : Fintype.card A ≤ 2) : IsEmpty (Higher A a₀) := by
  refine ⟨fun T => ?_⟩
  have h1 : (T.1.carrier.erase a₀).card ≤ (Finset.univ.erase a₀).card :=
    Finset.card_le_card (Finset.erase_subset_erase _ (Finset.subset_univ _))
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1
  have h2 := T.2
  unfold RigidSubset.deg at h2
  omega

variable (hVH : ∀ T : Higher A a₀, ValueUnitInversion (P.M (mu I T.1)))

variable [LinearOrder A] [Fintype A]

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
