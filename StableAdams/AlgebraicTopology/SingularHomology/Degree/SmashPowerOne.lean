module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.CellNaturality
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

open Topology StableAdams.ArithmeticFractureSquare.SuspensionSmash

noncomputable section

namespace StableAdams.SuspendedPowerMapDegree

universe u

variable {Y : Type u} [TopologicalSpace Y] (y₀ : Y)

def oneSmashProjection : Smash Y y₀ 1 → Y :=
  Quotient.lift (fun x : KPi Y 1 ↦ x 0) (by
    rintro x z (rfl | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
    · rfl
    · have hi0 : i = 0 := Subsingleton.elim _ _
      have hj0 : j = 0 := Subsingleton.elim _ _
      subst i; subst j
      exact hi.trans hj.symm)

def oneSmashSection (y : Y) : Smash Y y₀ 1 :=
  Smash.mk Y y₀ 1 (KPi.ofPi Y 1 (fun _ ↦ y))

theorem oneSmashProjection_mk (x : KPi Y 1) :
    oneSmashProjection y₀ (Smash.mk Y y₀ 1 x) = x 0 := rfl

theorem oneSmashProjection_section (y : Y) :
    oneSmashProjection y₀ (oneSmashSection y₀ y) = y := rfl

theorem oneSmashSection_projection (x : Smash Y y₀ 1) :
    oneSmashSection y₀ (oneSmashProjection y₀ x) = x := by
  obtain ⟨a, rfl⟩ := Smash.mk_surjective Y y₀ 1 x
  change Smash.mk Y y₀ 1 (KPi.ofPi Y 1 (fun _ ↦ a 0)) = Smash.mk Y y₀ 1 a
  apply congrArg (Smash.mk Y y₀ 1)
  funext i
  exact congrArg a (Subsingleton.elim 0 i)

theorem continuous_oneSmashProjection : Continuous (oneSmashProjection y₀) := by
  apply (Smash.isQuotientMap_mk Y y₀ 1).continuous_iff.mpr
  exact (continuous_apply 0).comp (KPi.continuous_toPi Y 1)

variable [UCompactlyGeneratedSpace.{u} Y]

theorem continuous_oneSmashSection : Continuous (oneSmashSection y₀) := by
  apply (Smash.continuous_mk Y y₀ 1).comp
  apply (KPi.continuous_iff Y 1 _).mpr
  exact continuous_pi (fun _ ↦ continuous_id)

def oneSmashHomeomorph : Smash Y y₀ 1 ≃ₜ Y where
  toFun := oneSmashProjection y₀
  invFun := oneSmashSection y₀
  left_inv := oneSmashSection_projection y₀
  right_inv := oneSmashProjection_section y₀
  continuous_toFun := continuous_oneSmashProjection y₀
  continuous_invFun := continuous_oneSmashSection y₀

variable {G G' : Type u} [TopologicalSpace G] [TopologicalSpace G'] [One G] [One G']

theorem oneSmashProjection_label_natural (f : G → G')
    (x : Smash (Susp G) (vMinus G) 1) :
    oneSmashProjection (vMinus G') (smashLabelMap 1 f x) =
      suspLabelMap f (oneSmashProjection (vMinus G) x) := by
  obtain ⟨a, rfl⟩ := Smash.mk_surjective _ _ 1 x
  rfl

end StableAdams.SuspendedPowerMapDegree
