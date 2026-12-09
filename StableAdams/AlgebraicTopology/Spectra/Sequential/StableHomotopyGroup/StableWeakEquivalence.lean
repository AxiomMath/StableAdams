module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable weak equivalences: detection by `π^seq`, closure properties

* `sequential-stable-homotopy-detection`: a map of sequential pointed simplicial spectra is a
  stable weak equivalence iff it induces isomorphisms (equivalently bijections) of the fixed
  realized-adjoint colimits `π_q^{seq}` for every integer `q`
  (`isStableWeakEquivalence_iff`, `isStableWeakEquivalence_iff_bijective`).
* `omega-spectra-levelwise-stable-detection`, the closure clauses: two-out-of-three
  (`stableWeakEquivalences_hasTwoOutOfThree`), retract closure
  (`stableWeakEquivalences_isStableUnderRetracts`), and level weak ⊆ stable weak
  (`levelWeak_le_stableWeak`).
-/

open CategoryTheory MorphismProperty

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks

open Spectrum

variable {E F : Spectrum.{u}}

/-- **Detection by the stable homotopy groups**: `W_st(f) ↔ ∀ q, π_q^{seq}(f)` is an iso. -/
theorem isStableWeakEquivalence_iff (f : E ⟶ F) :
    IsStableWeakEquivalence f ↔ ∀ q : ℤ, IsIso (stableHomotopyGroupMap f q) := Iff.rfl

theorem isStableWeakEquivalence_iff_bijective (f : E ⟶ F) :
    IsStableWeakEquivalence f ↔ ∀ q : ℤ, Function.Bijective (stableHomotopyGroupMap f q) := by
  simp only [isStableWeakEquivalence_iff, ConcreteCategory.isIso_iff_bijective]

/-- The stable weak equivalences as a class of morphisms. -/
def stableWeakEquivalences : MorphismProperty Spectrum.{u} :=
  fun _ _ f => IsStableWeakEquivalence f

lemma stableWeakEquivalences_eq_inverseImage (q : ℤ) {X Y : Spectrum.{u}} (f : X ⟶ Y) :
    IsIso (stableHomotopyGroupMap f q) ↔ isomorphisms _ ((stableFunctor q).map f) := Iff.rfl

/-- Two-out-of-three. -/
instance stableWeakEquivalences_hasTwoOutOfThree :
    (stableWeakEquivalences.{u}).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := IsStableWeakEquivalence.comp hf hg
  of_postcomp _ _ hg hfg := IsStableWeakEquivalence.of_comp_left hg hfg
  of_precomp _ _ hf hfg := IsStableWeakEquivalence.of_comp_right hf hfg

/-- Retract closure. -/
instance stableWeakEquivalences_isStableUnderRetracts :
    (stableWeakEquivalences.{u}).IsStableUnderRetracts where
  of_retract {X Y X' Y'} {f f'} h hf q := by
    have := (isomorphisms AddCommGrpCat.{u}).of_retract (h.map (stableFunctor q))
      (show isomorphisms _ ((stableFunctor q).map f') from hf q)
    exact this

/-- Level weak equivalences are stable weak equivalences. -/
theorem levelWeak_le_stableWeak {f : E ⟶ F} (hf : IsLevelWeakEquivalence f) :
    stableWeakEquivalences f :=
  isStableWeakEquivalence_of_isLevelWeakEquivalence hf

end StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks
