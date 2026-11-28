module

public import StableAdams.AlgebraicTopology.Hurewicz.Cubical.Isomorphism
public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
public import StableAdams.Topology.CWComplex.Whitehead.WeakEquivalenceLifting
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Order.CompletePartialOrder
import StableAdams.AlgebraicTopology.Hurewicz.Whitehead.FiniteRangeFiberHomology
import StableAdams.AlgebraicTopology.Hurewicz.Comparison.IntegralSpace
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
import StableAdams.AlgebraicTopology.Hurewicz.Whitehead.SimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite-range integral homology Whitehead comparison in every universe

The actual mapping-path fibre is simply connected by degree-two Hurewicz
and the homotopy sequence. Its finite homology vanishing then kills its
homotopy groups in that range. No vanishing of source π₂ is assumed.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.SerreSS
open StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.AbelianPresentation
open TauCeti StableAdams.ConnectiveComplexKTheory.HZ.Whitehead
open scoped Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

private theorem pi0_subsingletonU {A : Type u} [TopologicalSpace A]
    [PathConnectedSpace A] (a : A) : Subsingleton (HomotopyGroup (Fin 0) A a) :=
  (HomotopyGroup.pi0EquivZerothHomotopy).injective.subsingleton

/-- Degree-two homology comparison makes the actual endpoint map surjective on π₂. -/
theorem mappingPathEndpoint_pi2_surjectiveU {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y))
    (hX1 : ∀ x : X, Subsingleton (HomotopyGroup (Fin 1) X x))
    (hY1 : ∀ y : Y, Subsingleton (HomotopyGroup (Fin 1) Y y))
    (hH2 : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of KZ.{u} KZ.{u}) 2))
    (y₀ : Y) (e : fiber (endpointMap f) y₀) :
    Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 2)
      (endpointMap f) (fiber_spec e)) := by
  have := pathConnectedSpace_mappingPath f
  rw [sffcMap_eq]
  refine (bijective_homotopyMap_of_hurewiczU 0 (endpointMap f) (fiber_spec e)
    (fun j hj => ?_) (fun j hj => ?_)
    (mappingPathEndpoint_homology_isIsoU f 2 hH2)).2
  · rcases j with _ | _ | j
    · exact pi0_subsingletonU _
    · exact subsingleton_pi1_mappingPath f hX1 e.1
    · omega
  · rcases j with _ | _ | j
    · exact pi0_subsingletonU _
    · exact hY1 y₀
    · omega

/-- The actual homotopy fibre has trivial π₁, without requiring source or target π₂ to vanish. -/
theorem mappingPathFiber_pi1_subsingletonU {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y))
    (hX1 : ∀ x : X, Subsingleton (HomotopyGroup (Fin 1) X x))
    (hY1 : ∀ y : Y, Subsingleton (HomotopyGroup (Fin 1) Y y))
    (hH2 : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of KZ.{u} KZ.{u}) 2))
    (y₀ : Y) (e : fiber (endpointMap f) y₀) :
    Subsingleton (HomotopyGroup (Fin 1) (fiber (endpointMap f) y₀) e) := by
  obtain ⟨_, h2, h3, _, _⟩ := mappingPath_homotopy_sequence f y₀ e
  have hsurjB : Function.Surjective (fibBoundary (isSerreFibration_endpointMap f) e 1) := by
    intro c
    have hc : c ∈ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) (fiberIncl (endpointMap f) y₀)
        (rfl : fiberIncl (endpointMap f) y₀ e = e.1) ⁻¹'
          {(⟦GenLoop.const⟧ : HomotopyGroup (Fin 1) (mappingPath f) e.1)} :=
      (subsingleton_pi1_mappingPath f hX1 e.1).elim _ _
    rw [← h3 1] at hc
    exact hc
  have htriv : ∀ g, fibBoundary (isSerreFibration_endpointMap f) e 1 g =
      (⟦GenLoop.const⟧ : HomotopyGroup (Fin 1) (fiber (endpointMap f) y₀) e) := by
    intro g
    have hg : g ∈ Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (1 + 1))
        (endpointMap f) (fiber_spec e)) :=
      mappingPathEndpoint_pi2_surjectiveU f hX1 hY1 hH2 y₀ e g
    rw [h2 1] at hg
    exact hg
  refine ⟨fun a b => ?_⟩
  obtain ⟨g, rfl⟩ := hsurjB a
  obtain ⟨g', rfl⟩ := hsurjB b
  rw [htriv, htriv]

/-- Finite integral homology comparison kills fibre homotopy through the same degree. -/
theorem mappingPathFiber_homotopy_subsingletonU {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y))
    (hX1 : ∀ x : X, Subsingleton (HomotopyGroup (Fin 1) X x))
    (hY1 : ∀ y : Y, Subsingleton (HomotopyGroup (Fin 1) Y y)) (N : ℕ) (hN : 2 ≤ N)
    (hIso : ∀ i, i ≤ N → IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of KZ.{u} KZ.{u}) i))
    (hEpi : Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of KZ.{u} KZ.{u}) (N + 1)))
    (y₀ : Y) (j : ℕ) (hj : j ≤ N) (e : fiber (endpointMap f) y₀) :
    Subsingleton (HomotopyGroup (Fin j) (fiber (endpointMap f) y₀) e) := by
  have : PathConnectedSpace (fiber (endpointMap f) y₀) :=
    (mappingPathFiber_simple f hX1 hY1 y₀).1
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | _ | k
    · exact pi0_subsingletonU e
    · exact mappingPathFiber_pi1_subsingletonU f hX1 hY1 (hIso 2 hN) y₀ e
    · have hA : ∀ i < k + 2, Subsingleton (HomotopyGroup (Fin i)
          (fiber (endpointMap f) y₀) e) := fun i hi => ih i hi (by omega)
      have hS := mappingPathFiber_homology_subsingletonU f hX1 hY1 N hIso hEpi
        y₀ (k + 2) (by omega) hj
      let _ := hS
      have hM : Subsingleton (mathlibH KZ.{u}
          (fiberTop (TopCat.ofHom (endpointMap f) :
            TopCat.of (mappingPath f) ⟶ TopCat.of Y) y₀) (k + 2)) :=
        (abutmentEquiv KZ.{u} _ (k + 2)).symm.injective.subsingleton
      exact subsingleton_homotopy_of_hurewiczU k hA hM

private theorem endpoint_pi_bijectiveU {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y))
    (hX1 : ∀ x : X, Subsingleton (HomotopyGroup (Fin 1) X x))
    (hY1 : ∀ y : Y, Subsingleton (HomotopyGroup (Fin 1) Y y)) (N : ℕ) (hN : 2 ≤ N)
    (hIso : ∀ i, i ≤ N → IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of KZ.{u} KZ.{u}) i))
    (hEpi : Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of KZ.{u} KZ.{u}) (N + 1)))
    (y₀ : Y) (e : fiber (endpointMap f) y₀) (j : ℕ) (hj : j ≤ N) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j)
      (endpointMap f) (fiber_spec e)) := by
  have := pathConnectedSpace_mappingPath f
  obtain ⟨h1, h2, _, _, _⟩ := mappingPath_homotopy_sequence f y₀ e
  have hF := mappingPathFiber_homotopy_subsingletonU f hX1 hY1 N hN hIso hEpi y₀
  rcases j with _ | n
  · have := pi0_subsingletonU e.1
    have := pi0_subsingletonU y₀
    exact ⟨fun a b _ => Subsingleton.elim a b,
      fun c => ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩⟩
  · refine ⟨?_, ?_⟩
    · rw [sffcMap_eq]
      change Function.Injective (HomotopyGroup.mapHom (N := Fin (n + 1))
        (endpointMap f) (fiber_spec e))
      rw [injective_iff_map_eq_one]
      intro a ha
      have hmem : a ∈ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (n + 1))
          (endpointMap f) (fiber_spec e) ⁻¹'
            {(⟦GenLoop.const⟧ : HomotopyGroup (Fin (n + 1)) Y y₀)} := by
        change StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map _ _ a = _
        rw [sffcMap_eq, HomotopyGroup.mk_const_eq_one]
        exact ha
      rw [← h1 (n + 1)] at hmem
      obtain ⟨b, rfl⟩ := hmem
      have := hF (n + 1) hj e
      rw [Subsingleton.elim b 1, sffcMap_eq, ← HomotopyGroup.mapHom_apply, map_one]
      rfl
    · intro c
      have hc : c ∈ fibBoundary (isSerreFibration_endpointMap f) e n ⁻¹'
          {(⟦GenLoop.const⟧ : HomotopyGroup (Fin n) (fiber (endpointMap f) y₀) e)} :=
        (hF n (by omega) e).elim _ _
      rw [← h2 n] at hc
      exact hc

/-- A finite integral homology comparison between simply connected spaces is a finite homotopy comparison. -/
theorem bijective_homotopyMap_of_finite_homologyU {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y))
    (hX1 : ∀ x : X, Subsingleton (HomotopyGroup (Fin 1) X x))
    (hY1 : ∀ y : Y, Subsingleton (HomotopyGroup (Fin 1) Y y)) (N : ℕ) (hN : 2 ≤ N)
    (hIso : ∀ i, i ≤ N → IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of KZ.{u} KZ.{u}) i))
    (hEpi : Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of KZ.{u} KZ.{u}) (N + 1)))
    (j : ℕ) (hj : j ≤ N) (x : X) :
    Function.Bijective (HomotopyGroup.map (N := Fin j) f (rfl : f x = f x)) := by
  let e : fiber (endpointMap f) (f x) := ⟨mappingPathConst f x, rfl⟩
  have hc := (isCubicalWeakEquivalence_mappingPathConst f).2.2 j x
  have hp := endpoint_pi_bijectiveU f hX1 hY1 N hN hIso hEpi (f x) e j hj
  rw [← sffcMap_eq]
  change Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j)
    ((endpointMap f).comp (mappingPathConst f))
      (rfl : ((endpointMap f).comp (mappingPathConst f)) x =
        ((endpointMap f).comp (mappingPathConst f)) x))
  rw [StableAdams.ArithmeticFractureSquare.Serre.homotopyGroupMap_comp]
  exact hp.comp hc

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
