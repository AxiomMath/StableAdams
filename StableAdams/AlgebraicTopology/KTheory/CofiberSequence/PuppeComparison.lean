module

public import StableAdams.Topology.Homotopy.MappingCone.Puppe.Comparison
public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Homotopy.MappingCone.Puppe.HomotopyEquiv
import StableAdams.AlgebraicTopology.KTheory.K0.Space.PullbackHomotopy
import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Projection-cycle K₀ invariance under the genuine Puppe comparison

Compact-source K₀ homotopy invariance turns the explicit two-stage Puppe
homotopy into an additive equivalence. The comparison is pointed at the
outer cone apex and upper suspension pole, so it restricts to genuine
reduced projection-cycle K₀.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe

open StableAdams.SphereKTheory.TopologicalMappingCone
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The upper pole selected by the comparison's outer apex. -/
def targetPole (f : C(X, Y)) [Nonempty X] : Suspension Y :=
  Suspension.mk 1 (f (Classical.choice ‹Nonempty X›))

@[simp] theorem toSuspension_outer_apex (f : C(X, Y)) [Nonempty X] :
    toSuspension f (apex (collapse f)) = targetPole f := rfl

@[simp] theorem fromSuspension_targetPole (f : C(X, Y)) [Nonempty X] :
    fromSuspension f (targetPole f) = apex (collapse f) := by
  rw [targetPole, fromSuspension_mk, cylinder_one_eq_apex]

/-- The strict comparison-section identity gives one K₀ inverse law. -/
theorem KZeroSpace.map_section_comp_comparison (f : C(X, Y)) [Nonempty X] :
    (KZeroSpace.map (fromSuspension f)).comp
        (KZeroSpace.map (toSuspension f)) =
      AddMonoidHom.id (KZeroSpace (Suspension Y)) := by
  rw [← KZeroSpace.map_comp]
  have h : (toSuspension f).comp (fromSuspension f) =
      ContinuousMap.id (Suspension Y) := by
    apply ContinuousMap.ext
    exact toSuspension_fromSuspension f
  rw [h, KZeroSpace.map_id]

/-- The explicit reverse-composite homotopy gives the other K₀ inverse
law for compact first-cone and suspension spaces. -/
theorem KZeroSpace.map_comparison_comp_section (f : C(X, Y))
    [CompactSpace X] [CompactSpace Y] [Nonempty X] :
    (KZeroSpace.map (toSuspension f)).comp
        (KZeroSpace.map (fromSuspension f)) =
      AddMonoidHom.id (KZeroSpace (Space (collapse f))) := by
  letI : CompactSpace (Space f) := compactSpace f
  letI : CompactSpace (Suspension X) := Suspension.compactSpace
  letI : CompactSpace (Space (collapse f)) := compactSpace (collapse f)
  let H := comparisonCompositeHomotopy f
  let H' : C(Space (collapse f) × unitInterval, Space (collapse f)) :=
    ⟨fun p => H (p.2, p.1),
      H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  have hzero : homotopyMapSlice H' (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) =
      ContinuousMap.id (Space (collapse f)) := by
    apply ContinuousMap.ext
    intro z
    exact H.map_zero_left z
  have hone : homotopyMapSlice H' (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) =
      (fromSuspension f).comp (toSuspension f) := by
    apply ContinuousMap.ext
    intro z
    exact H.map_one_left z
  have h := KZeroSpace.map_homotopy H'
  rw [hzero, hone, KZeroSpace.map_id, KZeroSpace.map_comp] at h
  exact h.symm

/-- The actual pointed reduced projection-cycle K₀ equivalence induced by
the Puppe maps, with outer apex and upper suspension pole. -/
def reducedKZeroEquiv (f : C(X, Y))
    [CompactSpace X] [CompactSpace Y] [Nonempty X] :
    ReducedKZeroSpace (Space (collapse f)) (apex (collapse f)) ≃+
      ReducedKZeroSpace (Suspension Y) (targetPole f) where
  toFun a := ⟨KZeroSpace.map (fromSuspension f) a.1, by
    change KZeroSpace.pointEval (targetPole f)
      (KZeroSpace.map (fromSuspension f) a.1) = 0
    rw [KZeroSpace.pointEval_map, fromSuspension_targetPole]
    exact a.2⟩
  invFun b := ⟨KZeroSpace.map (toSuspension f) b.1, by
    change KZeroSpace.pointEval (apex (collapse f))
      (KZeroSpace.map (toSuspension f) b.1) = 0
    rw [KZeroSpace.pointEval_map, toSuspension_outer_apex]
    exact b.2⟩
  left_inv a := by
    apply Subtype.ext
    exact DFunLike.congr_fun (KZeroSpace.map_comparison_comp_section f) a.1
  right_inv b := by
    apply Subtype.ext
    exact DFunLike.congr_fun (KZeroSpace.map_section_comp_comparison f) b.1
  map_add' a b := by
    apply Subtype.ext
    exact map_add (KZeroSpace.map (fromSuspension f)) a.1 b.1

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe
