module

public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.K0.Space.PullbackHomotopy
import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The compact-source mapping-cone K₀ obstruction

The actual cylinder in a mapping cone gives the homotopy from the attaching
map followed by base inclusion to the cone apex. Its K₀ consequence is a
necessary condition for extending a base class over the cone.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restriction to the base followed by pullback along the attaching map
agrees with constant evaluation at the cone apex.  The equality uses the
checked compact-source K₀ homotopy invariance on the actual cylinder. -/
theorem attaching_restriction_eq_constant (f : C(X, Y)) [CompactSpace X]
    (a : KZeroSpace (Space f)) :
    KZeroSpace.map f (restriction f a) =
      KZeroSpace.constant X (KZeroSpace.pointEval (apex f) a) := by
  have hzero : homotopyMapSlice (cylinder f)
      (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = (base f).comp f := by
    apply ContinuousMap.ext
    intro x
    exact (base_eq_cylinder_zero f x).symm
  have hone : homotopyMapSlice (cylinder f)
      (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) =
        ContinuousMap.const X (apex f) := by
    apply ContinuousMap.ext
    intro x
    exact cylinder_one_eq_apex f x
  have h := DFunLike.congr_fun (KZeroSpace.map_homotopy (cylinder f)) a
  rw [hzero, hone] at h
  calc
    KZeroSpace.map f (restriction f a) =
        KZeroSpace.map ((base f).comp f) a := by
      exact (DFunLike.congr_fun (KZeroSpace.map_comp f (base f)) a).symm
    _ = KZeroSpace.map (ContinuousMap.const X (apex f)) a := h
    _ = KZeroSpace.constant X (KZeroSpace.pointEval (apex f) a) :=
      KZeroSpace.map_const (apex f) a


end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
