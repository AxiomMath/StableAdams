module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.CellNaturality
public import StableAdams.Topology.Homotopy.Suspension.Basic
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Circle.NerveLevels
import Mathlib.Tactic.Linter.HaveILetI
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The compact circle suspension is the standard 2-sphere

Identify the analytic quotient with the unreduced cone suspension, carrying
the lower vertex to the cone tip.
-/

open Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SuspensionSmash

variable {G H : Type u} [TopologicalSpace G] [TopologicalSpace H]

/-- Carry a homeomorphism of the label spaces through the suspension quotient. -/
def suspLabelHomeomorph (e : G ≃ₜ H) : Susp G ≃ₜ Susp H where
  toFun := suspLabelMap e
  invFun := suspLabelMap e.symm
  left_inv x := by
    obtain ⟨⟨z, t⟩, rfl⟩ := Susp.mk_surjective G x
    simp only [suspLabelMap_mk, e.symm_apply_apply]
  right_inv x := by
    obtain ⟨⟨z, t⟩, rfl⟩ := Susp.mk_surjective H x
    simp only [suspLabelMap_mk, e.apply_symm_apply]
  continuous_toFun := continuous_suspLabelMap e.continuous
  continuous_invFun := continuous_suspLabelMap e.symm.continuous

private def coneSuspensionPre (G : Type u) [TopologicalSpace G] [One G] :
    StableAdams.AlgebraicPermutativeCategories.ConePre G Unit → Susp G
  | .inl _ => vMinus G
  | .inr (.inl _) => vPlus G
  | .inr (.inr x) => Susp.mk G x

/-- The analytic two-pole quotient and the unreduced cone suspension agree,
including the specified lower vertex. -/
def suspensionConeHomeomorph (G : Type u) [TopologicalSpace G] [One G] :
    Susp G ≃ₜ StableAdams.AlgebraicPermutativeCategories.Susp G where
  toFun := Quotient.lift (fun x : G × unitInterval => StableAdams.AlgebraicPermutativeCategories.Susp.mk x.1 x.2) (by
    rintro ⟨z, t⟩ ⟨w, s⟩ (h | ⟨ht, hs⟩ | ⟨ht, hs⟩)
    · exact congrArg (fun p : G × unitInterval => StableAdams.AlgebraicPermutativeCategories.Susp.mk p.1 p.2) h
    · change t = 0 at ht
      change s = 0 at hs
      subst t
      subst s
      exact (Quot.sound (StableAdams.AlgebraicPermutativeCategories.ConeRel.tip z)).trans
        (Quot.sound (StableAdams.AlgebraicPermutativeCategories.ConeRel.tip w)).symm
    · change t = 1 at ht
      change s = 1 at hs
      subst t
      subst s
      exact (Quot.sound (StableAdams.AlgebraicPermutativeCategories.ConeRel.base z)).trans
        (Quot.sound (StableAdams.AlgebraicPermutativeCategories.ConeRel.base w)).symm)
  invFun := Quot.lift (coneSuspensionPre G) (by
    intro x y h
    cases h with
    | tip z => exact Susp.mk_zero z
    | base z => exact Susp.mk_one z)
  left_inv x := by
    obtain ⟨⟨z, t⟩, rfl⟩ := Susp.mk_surjective G x
    rfl
  right_inv x := by
    induction x using Quot.ind with
    | mk x =>
      rcases x with ⟨⟩ | ⟨⟩ | ⟨z, t⟩
      · exact Quot.sound (StableAdams.AlgebraicPermutativeCategories.ConeRel.tip (1 : G))
      · exact Quot.sound (StableAdams.AlgebraicPermutativeCategories.ConeRel.base (1 : G))
      · rfl
  continuous_toFun := (Susp.isQuotientMap_mk G).continuous_iff.2
    (continuous_quot_mk.comp (continuous_inr.comp continuous_inr))
  continuous_invFun := continuous_quot_lift _
    (continuous_sum_dom.2 ⟨continuous_const, continuous_sum_dom.2
      ⟨continuous_const, Susp.continuous_mk G⟩⟩)

@[simp]
theorem suspensionConeHomeomorph_vMinus (G : Type u) [TopologicalSpace G] [One G] :
    suspensionConeHomeomorph G (vMinus G) = StableAdams.AlgebraicPermutativeCategories.Susp.vminus G :=
  Quot.sound (StableAdams.AlgebraicPermutativeCategories.ConeRel.tip (1 : G))

/-- The circle-label suspension is a standard 2-sphere. -/
def circleSuspensionSphereHomeomorph : Susp Circle ≃ₜ TopCat.sphere.{0} 2 :=
  let e : Circle ≃ₜ StableAdams.AlgebraicPermutativeCategories.Sph 1 :=
    StableAdams.ConnectiveComplexKTheory.circleHomeomorphSphere.trans Homeomorph.ulift
  letI : One (StableAdams.AlgebraicPermutativeCategories.Sph 1) := ⟨e 1⟩
  (suspLabelHomeomorph e).trans
    ((suspensionConeHomeomorph (StableAdams.AlgebraicPermutativeCategories.Sph 1)).trans
      ((StableAdams.AlgebraicPermutativeCategories.suspSphereHomeomorph (m := 2)).trans Homeomorph.ulift.symm))

/-- The lower vertex maps to the north pole of the standard sphere. -/
theorem circleSuspensionSphereHomeomorph_vMinus :
    (circleSuspensionSphereHomeomorph (vMinus Circle)).down =
      StableAdams.AlgebraicPermutativeCategories.northPole 2 := by
  let e : Circle ≃ₜ StableAdams.AlgebraicPermutativeCategories.Sph 1 :=
    StableAdams.ConnectiveComplexKTheory.circleHomeomorphSphere.trans Homeomorph.ulift
  letI : One (StableAdams.AlgebraicPermutativeCategories.Sph 1) := ⟨e 1⟩
  change (StableAdams.AlgebraicPermutativeCategories.suspSphereHomeomorph (m := 2)
    (suspensionConeHomeomorph (StableAdams.AlgebraicPermutativeCategories.Sph 1) (vMinus (StableAdams.AlgebraicPermutativeCategories.Sph 1))) :
      StableAdams.AlgebraicPermutativeCategories.E 3) = StableAdams.AlgebraicPermutativeCategories.northPole 2
  rw [suspensionConeHomeomorph_vMinus]
  exact (StableAdams.AlgebraicPermutativeCategories.unreduced_euclidean_suspension_homeomorphism (m := 2)).2.2.1

end StableAdams.ArithmeticFractureSquare.SuspensionSmash
