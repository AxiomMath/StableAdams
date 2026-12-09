module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.FreeCategory.FreeLength
public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.UniverseZero.LatchingUnion
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.FreeCategory.GraphRetraction
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy pushouts of nerves of free categories from pushouts of graphs

Generic. Let `j : A ⥤ V`, `i : A ⥤ B`, `r : V ⥤ D`, `s : B ⥤ D` be a commutative square of
categories carrying free lengths, such that each functor carries graphs to graphs
(`Fl _ 1`, simplices of total length `≤ 1`), `N i` is a monomorphism, and the square of graphs is
a pushout of simplicial sets.

* **`nerve_hpo_of_graph`**: the canonical map `N V ⊔_{N A} N B ⟶ N D` is a weak equivalence.

Proof: the graph inclusions are weak (`Fl_one_weak`); the gluing lemma compares the
pushout of graphs `Fl_1 D` with the pushout of nerves; two-out-of-three with `Fl_1 D ⊆ N D`.

This is the fixed-degree input (D1) of the route in `PLAN.md`, in a form where the remaining
content is purely combinatorial (the square of graphs is a pushout).
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration

open StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch

variable {A B V D : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} V] [Category.{u} D]
  (LA : FreeLen A) (LB : FreeLen B) (LV : FreeLen V) (LD : FreeLen D)
  (j : A ⥤ V) (i : A ⥤ B) (r : V ⥤ D) (s : B ⥤ D)

lemma mono_res_of_mono {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] (Q : X.Subcomplex) (Q' : Y.Subcomplex)
    (h : Q ≤ Q'.preimage f) : Mono (res f Q Q' h) := by
  have : Mono (res f Q Q' h ≫ Q'.ι) := by rw [res_ι]; infer_instance
  exact mono_of_mono _ Q'.ι

/-- **The homotopy pushout of nerves from a pushout of graphs.** -/
theorem nerve_hpo_of_graph (w : nerveMap j ≫ nerveMap r = nerveMap i ≫ nerveMap s)
    [Mono (nerveMap i)]
    (hj : Fl LA 1 ≤ (Fl LV 1).preimage (nerveMap j)) (hi : Fl LA 1 ≤ (Fl LB 1).preimage (nerveMap i))
    (hr : Fl LV 1 ≤ (Fl LD 1).preimage (nerveMap r)) (hs : Fl LB 1 ≤ (Fl LD 1).preimage (nerveMap s))
    (hpo : IsPushout (res (nerveMap j) _ _ hj) (res (nerveMap i) _ _ hi) (res (nerveMap r) _ _ hr)
      (res (nerveMap s) _ _ hs)) :
    SSetW.IsWeakEquivalence (pushout.desc (nerveMap r) (nerveMap s) w) := by
  have : Mono (res (nerveMap i) _ _ hi) := mono_res_of_mono _ _ _ hi
  let H := IsPushout.of_hasPushout (nerveMap j) (nerveMap i)
  let ψ : (Fl LD 1 : SSet.{u}) ⟶ pushout (nerveMap j) (nerveMap i) :=
    hpo.desc ((Fl LV 1).ι ≫ pushout.inl _ _) ((Fl LB 1).ι ≫ pushout.inr _ _) (by
      rw [← Category.assoc, res_ι, Category.assoc, pushout.condition, ← Category.assoc,
        ← Category.assoc, res_ι])
  have hψ : SSetW.IsWeakEquivalence ψ :=
    SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout' hpo H (Fl LA 1).ι (Fl LV 1).ι (Fl LB 1).ι ψ
      (res_ι _ _ _ _) (res_ι _ _ _ _) (hpo.inl_desc _ _ _) (hpo.inr_desc _ _ _)
      (Fl_one_weak LA) (Fl_one_weak LV) (Fl_one_weak LB)
  have hc : ψ ≫ pushout.desc (nerveMap r) (nerveMap s) w = (Fl LD 1).ι := by
    refine hpo.hom_ext ?_ ?_
    · rw [hpo.inl_desc_assoc, Category.assoc, pushout.inl_desc, res_ι]
    · rw [hpo.inr_desc_assoc, Category.assoc, pushout.inr_desc, res_ι]
  have h2 : SSetW.IsWeakEquivalence (ψ ≫ pushout.desc (nerveMap r) (nerveMap s) w) := by
    rw [hc]; exact Fl_one_weak LD
  exact SSetW.IsWeakEquivalence.of_comp_right hψ h2

end StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration
