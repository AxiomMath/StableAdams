module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.Morphisms.Etale.Rigidity
import StableAdams.AlgebraicGeometry.Morphisms.WidePullbackAffine
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finitely many components in the Čech terms of a compact étale map

Let `Y` be a locally Noetherian scheme and `b : B ⟶ Y` étale with `B` quasi-compact.

* `etale_widePullback_base`: the base of a wide pullback of étale maps is étale;
* `compactSpace_widePullback`: a wide pullback of quasi-compact schemes over a quasi-separated base
  is quasi-compact (through `wpSuccIso`);
* `finite_connectedComponents_of_open`: a compact space whose connected components are open has
  finitely many;
* **`finite_cech_components`**: every term `B ×_Y ⋯ ×_Y B` of the Čech nerve of `b` has finitely many
  connected components.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

variable {Y : Scheme.{u}}

/-- **The base of a wide pullback of étale maps is étale.** -/
theorem etale_widePullback_base : ∀ (n : ℕ) (T : Fin (n + 1) → Scheme.{u}) (t : ∀ i, T i ⟶ Y),
    (∀ i, Etale (t i)) → Etale (WidePullback.base t)
  | 0, T, t, ht => by
    have := ht 0
    rw [← WidePullback.π_arrow t 0]
    have : WidePullback.π t 0 = (wpZeroIso T t).hom := rfl
    rw [this]
    infer_instance
  | n + 1, T, t, ht => by
    have := etale_widePullback_base n (fun i => T i.castSucc) (fun i => t i.castSucc) fun i => ht _
    have := ht (Fin.last _)
    have e : WidePullback.base t = (wpSuccIso n T t).hom ≫ pullback.fst _ _ ≫
        WidePullback.base fun i : Fin (n + 1) => t i.castSucc := by
      change _ = pullback.lift _ _ _ ≫ _
      rw [pullback.lift_fst_assoc, WidePullback.lift_base]
    rw [e]
    infer_instance

/-- **Wide pullbacks of quasi-compact schemes over a quasi-separated base are quasi-compact.** -/
theorem compactSpace_widePullback [QuasiSeparatedSpace Y] : ∀ (n : ℕ) (T : Fin (n + 1) → Scheme.{u})
    (t : ∀ i, T i ⟶ Y), (∀ i, CompactSpace (T i)) →
      CompactSpace ↥(widePullback (C := Scheme.{u}) Y T t)
  | 0, T, t, hT => by
    have := hT 0
    exact (wpZeroIso T t).inv.surjective.compactSpace (wpZeroIso T t).inv.continuous
  | n + 1, T, t, hT => by
    have := compactSpace_widePullback n (fun i => T i.castSucc) (fun i => t i.castSucc)
      fun i => hT _
    have := hT (Fin.last _)
    exact (wpSuccIso n T t).inv.surjective.compactSpace (wpSuccIso n T t).inv.continuous

/-- A compact space whose connected components are open has finitely many. -/
theorem finite_connectedComponents_of_open {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (h : ∀ x : α, IsOpen (connectedComponent x)) : Finite (_root_.ConnectedComponents α) := by
  have : DiscreteTopology (_root_.ConnectedComponents α) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun c => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage,
      connectedComponents_preimage_singleton]
    exact h x
  exact finite_of_compact_of_discrete

/-- **The Čech terms of a quasi-compact étale map have finitely many components.** -/
theorem finite_cech_components [IsLocallyNoetherian Y] {B : Scheme.{u}} [CompactSpace B]
    (b : B ⟶ Y) [Etale b] (n : ℕ) :
    Finite (_root_.ConnectedComponents ↥(widePullback (C := Scheme.{u}) Y (fun _ : Fin (n + 1) => B)
      fun _ => b)) := by
  have := compactSpace_widePullback n _ (fun _ : Fin (n + 1) => b) fun _ => inferInstance
  have := etale_widePullback_base n _ (fun _ : Fin (n + 1) => b) fun _ => inferInstance
  have : IsLocallyNoetherian (widePullback (C := Scheme.{u}) Y (fun _ : Fin (n + 1) => B)
      fun _ => b) :=
    LocallyOfFiniteType.isLocallyNoetherian (WidePullback.base fun _ : Fin (n + 1) => b)
  exact finite_connectedComponents_of_open fun x =>
    (StableAdams.AlgebraicPermutativeCategories.locally_noetherian_components_open.2 _ x).1

end HolimTot

end StableAdams.EtaleHomotopyType
