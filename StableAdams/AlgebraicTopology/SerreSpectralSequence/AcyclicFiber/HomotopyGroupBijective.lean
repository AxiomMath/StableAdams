module

import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.Fiber
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
public import StableAdams.Topology.CWComplex.Whitehead.WeakEquivalenceLifting
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Hurewicz.AcyclicSpace
import StableAdams.AlgebraicTopology.Hurewicz.DegreeOne.Vanishing
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import StableAdams.AlgebraicTopology.Hurewicz.Whitehead.SimplyConnected
import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.SerreSS
  StableAdams.ArithmeticFractureSquare.SerreSingularTransport HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.ArithmeticFractureSquare.FilteredSpectral

namespace StableAdams.McDuffSegalGroupCompletion.FibreAcyclic

open StableAdams.ConnectiveComplexKTheory.HZ.Whitehead

abbrev endpointTop {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : TopCat.of (mappingPath f) ⟶ TopCat.of Y :=
  TopCat.ofHom (endpointMap f)

private theorem pi0_subsingleton {A : Type 1} [TopologicalSpace A]
    [PathConnectedSpace A] (a : A) : Subsingleton (HomotopyGroup (Fin 0) A a) :=
  (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero a).mp
    inferInstance

section Fibre

variable {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X]
  (f : C(X, Y)) (y₀ : Y) (e : fiber (endpointMap f) y₀)

omit [PathConnectedSpace X] in
lemma pt0_self_eq_const :
    pt0 e e = (⟦GenLoop.const⟧ : HomotopyGroup (Fin 0) (fiber (endpointMap f) y₀) e) := by
  unfold Serre.pt0
  exact congrArg _ (GenLoop.ext _ _ fun _ => rfl)

lemma map_const_eq {Z W : Type 1} [TopologicalSpace Z] [TopologicalSpace W] (g : C(Z, W)) {z : Z} {w : W}
    (h : g z = w) (n : ℕ) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) g h ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ :=
  congrArg _ (GenLoop.ext _ _ fun _ => h)

/-- **The homotopy fibre is path connected** when `π₁` of the endpoint map is onto. -/
theorem fibre_pathConnected
    (hs : Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) (endpointMap f) (fiber_spec e))) :
    PathConnectedSpace (fiber (endpointMap f) y₀) := by
  have := pathConnectedSpace_mappingPath f
  obtain ⟨-, h2, -, -, -⟩ := mappingPath_homotopy_sequence f y₀ e
  have H : ∀ x : fiber (endpointMap f) y₀, Joined e x := fun x => by
    obtain ⟨g, hg⟩ := (joined_iff_exists_liftAct (isSerreFibration_endpointMap f) e e x).1
      (PathConnectedSpace.joined _ _)
    have hb : fibBoundary (isSerreFibration_endpointMap f) e 0 g = ⟦GenLoop.const⟧ := by
      have hr : g ∈ Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (0 + 1)) (endpointMap f) (fiber_spec e)) :=
        hs g
      rw [h2 0] at hr
      exact hr
    rw [pt0_self_eq_const] at hg
    have he : pt0 e e = pt0 e x := by
      rw [pt0_self_eq_const, ← hg]
      exact hb.symm
    exact (pt0_eq_iff e e x).1 he
  exact ⟨⟨e⟩, fun x x' => (H x).symm.trans (H x')⟩

variable (hp1 : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) (endpointMap f) (fiber_spec e)))
  (hF : ∀ m, 0 < m → Subsingleton (singH (ULift.{1} ℤ) (fiberTop (endpointTop f) y₀) m))

omit [PathConnectedSpace X] in
include hp1 in
/-- Every class of `π₁(F)` is a boundary: `π₁(F)` is the image of `π₂(Y)`. -/
theorem mem_range_boundary_one (c : HomotopyGroup (Fin 1) (fiber (endpointMap f) y₀) e) :
    c ∈ Set.range (fibBoundary (isSerreFibration_endpointMap f) e 1) := by
  obtain ⟨h1, -, h3, -, -⟩ := mappingPath_homotopy_sequence f y₀ e
  rw [h3 1]
  have hc : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) (fiberIncl (endpointMap f) y₀)
      (rfl : fiberIncl (endpointMap f) y₀ e = e.1) c ∈ Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1)
        (fiberIncl (endpointMap f) y₀) (rfl : fiberIncl (endpointMap f) y₀ e = e.1)) := ⟨c, rfl⟩
  rw [h1 1] at hc
  exact hp1.1 (hc.trans (map_const_eq _ (fiber_spec e) 1).symm)

include hp1 hF in
/-- **`π₁` of an acyclic homotopy fibre is trivial** (no simple connectivity assumed). -/
theorem fibre_pi1_subsingleton : Subsingleton (HomotopyGroup (Fin 1) (fiber (endpointMap f) y₀) e) := by
  have hpc := fibre_pathConnected f y₀ e hp1.2
  have hcomm : ∀ a b : HomotopyGroup (Fin 1) (fiber (endpointMap f) y₀) e, a * b = b * a := by
    intro a b
    obtain ⟨g, rfl⟩ := mem_range_boundary_one f y₀ e hp1 a
    obtain ⟨g', rfl⟩ := mem_range_boundary_one f y₀ e hp1 b
    rw [← fibBoundaryHom_apply, ← fibBoundaryHom_apply, ← map_mul, ← map_mul, mul_comm]
  exact pi1_subsingleton_of_singH_zero e hcomm (hF 1 one_pos)

include hp1 hF in
/-- **The acyclic homotopy fibre has trivial homotopy groups** at the base point. -/
theorem fibre_pi_subsingleton' :
    ∀ j : ℕ, Subsingleton (HomotopyGroup (Fin j) (fiber (endpointMap f) y₀) e) := by
  have hpc := fibre_pathConnected f y₀ e hp1.2
  have hpi := fibre_pi1_subsingleton f y₀ e hp1 hF
  exact fun j => all_homotopy_subsingleton_of_singH_zero e
    (fun a b => hpi.elim (a * b) (b * a)) (fun n => hF (n + 1) (by omega)) j

include hp1 hF in
/-- **The endpoint map is bijective on every homotopy group at `e`.** -/
theorem bijective_pi_endP' [PathConnectedSpace Y] (j : ℕ) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (endpointMap f) (fiber_spec e)) := by
  have : PathConnectedSpace (mappingPath f) := pathConnectedSpace_mappingPath f
  obtain ⟨h1, h2, -, -, -⟩ := mappingPath_homotopy_sequence f y₀ e
  have hF' := fibre_pi_subsingleton' f y₀ e hp1 hF
  rcases j with _ | n
  · have := pi0_subsingleton e.1
    have := pi0_subsingleton y₀
    refine ⟨fun a b _ => Subsingleton.elim a b, fun c => ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩⟩
  · refine ⟨?_, ?_⟩
    · rw [sffcMap_eq]
      change Function.Injective (HomotopyGroup.mapHom (N := Fin (n + 1)) (endpointMap f) (fiber_spec e))
      rw [injective_iff_map_eq_one]
      intro a ha
      have hmem : a ∈ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (n + 1)) (endpointMap f) (fiber_spec e) ⁻¹'
          {(⟦GenLoop.const⟧ : HomotopyGroup (Fin (n + 1)) Y y₀)} := by
        change StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map _ _ a = _
        rw [sffcMap_eq, HomotopyGroup.mk_const_eq_one]
        exact ha
      rw [← h1 (n + 1)] at hmem
      obtain ⟨b, rfl⟩ := hmem
      have := hF' (n + 1)
      rw [Subsingleton.elim b 1, sffcMap_eq, ← HomotopyGroup.mapHom_apply, map_one]
      rfl
    · intro c
      have hc : c ∈ fibBoundary (isSerreFibration_endpointMap f) e n ⁻¹'
          {(⟦GenLoop.const⟧ : HomotopyGroup (Fin n) (fiber (endpointMap f) y₀) e)} :=
        (hF' n).elim _ _
      rw [← h2 n] at hc
      exact hc

end Fibre

/-- **Weak equivalences from acyclic homotopy fibres.** A map `f` of path-connected spaces which is bijective on
`π₁` at every point and whose homotopy fibres over every point of the image are integrally acyclic is bijective on
every homotopy group at every point. -/
theorem bijective_homotopyGroupMap_of_fibre_acyclic {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y))
    (h1 : ∀ x : X, Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) f (rfl : f x = f x)))
    (hF : ∀ x : X, ∀ m, 0 < m → Subsingleton (singH (ULift.{1} ℤ) (fiberTop (endpointTop f) (f x)) m))
    (n : ℕ) (x : X) : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) f (rfl : f x = f x)) := by
  let e : fiber (endpointMap f) (f x) := ⟨mappingPathConst f x, rfl⟩
  have hcomp : ∀ j, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) ((endpointMap f).comp (mappingPathConst f))
      (rfl : ((endpointMap f).comp (mappingPathConst f)) x = ((endpointMap f).comp (mappingPathConst f)) x) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (endpointMap f) (fiber_spec e) ∘
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (mappingPathConst f) (rfl : mappingPathConst f x = mappingPathConst f x) :=
    fun j => homotopyGroupMap_comp (endpointMap f) (mappingPathConst f) j x
  have hc : ∀ j, Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (mappingPathConst f)
      (rfl : mappingPathConst f x = mappingPathConst f x)) := by
    intro j
    rw [sffcMap_eq]
    exact (isCubicalWeakEquivalence_mappingPathConst f).2.2 j x
  have hp1 : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) (endpointMap f) (fiber_spec e)) := by
    have h := h1 x
    change Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) ((endpointMap f).comp (mappingPathConst f))
      (rfl : ((endpointMap f).comp (mappingPathConst f)) x = ((endpointMap f).comp (mappingPathConst f)) x)) at h
    rw [hcomp 1] at h
    exact ⟨h.1.of_comp_right (hc 1).2, h.2.of_comp⟩
  have hp := bijective_pi_endP' f (f x) e hp1 (hF x) n
  change Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) ((endpointMap f).comp (mappingPathConst f))
    (rfl : ((endpointMap f).comp (mappingPathConst f)) x = ((endpointMap f).comp (mappingPathConst f)) x))
  rw [hcomp n]
  exact hp.comp (hc n)

end StableAdams.McDuffSegalGroupCompletion.FibreAcyclic
