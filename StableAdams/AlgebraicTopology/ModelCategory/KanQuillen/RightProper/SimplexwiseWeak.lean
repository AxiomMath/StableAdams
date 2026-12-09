module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplexwise weak maps over a base

A map `f : E → E'` over `S` is simplexwise weak (`W_sx`) if for every simplex `τ : Δ[r] → S`,
degenerate ones included, the induced map `E ×_S Δ[r] → E' ×_S Δ[r]` is a Kan–Quillen weak
equivalence (`StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence`). The class has two-out-of-three and is stable
under restriction along any map of bases, in particular along `N F` for a functor `F` of small
categories.
-/

open CategoryTheory Limits Simplicial

namespace StableAdams.SectionedFibrationClassification

universe u

namespace Sx

open StableAdams.GammaSpaceHomotopyTheory SSet

variable {S E E' E'' : SSet.{u}}

/-- The induced map of pullbacks along a simplex. -/
noncomputable def pbMap {p : E ⟶ S} {p' : E' ⟶ S} (f : E ⟶ E') (hf : f ≫ p' = p) {r : ℕ} (τ : Δ[r] ⟶ S) :
    pullback p τ ⟶ pullback p' τ :=
  pullback.map p τ p' τ f (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hf]) (by simp)

/-- **Simplexwise weak maps** over `S`. -/
def IsSxWeak (p : E ⟶ S) (p' : E' ⟶ S) (f : E ⟶ E') (hf : f ≫ p' = p) : Prop :=
  ∀ (r : ℕ) (τ : Δ[r] ⟶ S), SSetW.IsWeakEquivalence (pbMap f hf τ)

lemma pbMap_fst {p : E ⟶ S} {p' : E' ⟶ S} (f : E ⟶ E') (hf : f ≫ p' = p) {r : ℕ} (τ : Δ[r] ⟶ S) :
    pbMap f hf τ ≫ pullback.fst p' τ = pullback.fst p τ ≫ f := pullback.lift_fst _ _ _

lemma pbMap_snd {p : E ⟶ S} {p' : E' ⟶ S} (f : E ⟶ E') (hf : f ≫ p' = p) {r : ℕ} (τ : Δ[r] ⟶ S) :
    pbMap f hf τ ≫ pullback.snd p' τ = pullback.snd p τ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

variable {p : E ⟶ S} {p' : E' ⟶ S} {p'' : E'' ⟶ S} {f : E ⟶ E'} {hf : f ≫ p' = p} {g : E' ⟶ E''}
  {hg : g ≫ p'' = p'}

end Sx

end StableAdams.SectionedFibrationClassification
