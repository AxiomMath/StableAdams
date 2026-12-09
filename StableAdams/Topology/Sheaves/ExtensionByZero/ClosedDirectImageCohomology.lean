/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.Cohomology.Pullback
public import StableAdams.Algebra.Homology.DerivedCategory.Ext.ExactAdjunction
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.Cohomology.Devissage
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.SerreLocusRestriction
import StableAdams.Topology.Sheaves.ExtensionByZero.VanishingOnClosed
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cohomology with coefficients in `i_* G` is cohomology of the stratum, naturally in the open

Let `i : Z ⟶ X` be injective... more precisely finite and closed (`IsFiniteClosed`), and `G` a sheaf on `Z`. For an
open `U ⊆ X` the map

`stratRes : H^n(U; i_* G) ⟶ H^n(i⁻¹U; G)`, `x ↦ ε_G ∘ i^*(x)` (`extPull` followed by the counit)

is bijective (`stratRes_bijective`: the derived adjunction `extAdj_bijective_push`, transported along
`i^* ℤ_U ≅ ℤ_{i⁻¹U}`), and commutes with restriction to smaller opens (`stratRes_extRes`). Hence restriction on
`H^n(-; i_* G)` between `V ≤ U` is bijective as soon as restriction on `H^n(-; G)` between `i⁻¹V ≤ i⁻¹U` is
(`extRes_push_bijective`).

This is the stratum row of the restriction sequence `0 ⟶ j_! k ⟶ k ⟶ i_* k ⟶ 0`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StableAdams.EtaleHomotopyType.FiniteAnalytic

variable {Z X : TopCat.{0}} (i : Z ⟶ X) (G : OSh Z)

/-- `H^n(U; i_* G) ⟶ H^n(i⁻¹U; G)`. -/
def stratRes (U : Opens X) (n : ℕ) (x : Ext.{0} (freeOpen U) ((oPush i).obj G) n) :
    Ext.{0} (freeOpen ((Opens.map i).obj U)) G n :=
  (extPull i U _ n x).comp (Ext.mk₀ ((oAdj i).counit.app G)) (add_zero n)

lemma stratRes_eq (U : Opens X) (n : ℕ) (x : Ext.{0} (freeOpen U) ((oPush i).obj G) n) :
    stratRes i G U n x = (Ext.mk₀ (freePullOpenIso i U).inv).comp
      (extAdj.{0} (oAdj i) (freeOpen U) G n x) (zero_add n) := by
  rw [stratRes, extPull_apply, extAdj_apply, Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega)]

/-- **`stratRes` is bijective** for a finite closed map. -/
theorem stratRes_bijective (hi : IsFiniteClosed i) (U : Opens X) (n : ℕ) :
    Function.Bijective (stratRes i G U n) := by
  have : (oPush i).PreservesHomology := preservesHomology_pushforward i hi
  have : PreservesFiniteColimits (oPush i) := Functor.preservesFiniteColimits_of_preservesHomology _
  have hA := extAdj_bijective_push i hi (freeOpen U) G n
  have hL : Function.Bijective (fun y : Ext.{0} ((oPull i).obj (freeOpen U)) G n =>
      (Ext.mk₀ (freePullOpenIso i U).inv).comp y (zero_add n)) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun z => (Ext.mk₀ (freePullOpenIso i U).hom).comp z (zero_add n),
      fun y => ?_, fun z => ?_⟩
    · dsimp only
      rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp]
    · dsimp only
      rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp]
  have : stratRes i G U n = (fun y => (Ext.mk₀ (freePullOpenIso i U).inv).comp y (zero_add n)) ∘
      extAdj.{0} (oAdj i) (freeOpen U) G n := funext fun x => stratRes_eq i G U n x
  rw [this]
  exact hL.comp hA

/-- **`stratRes` commutes with restriction.** -/
theorem stratRes_extRes {V U : Opens X} (h : V ≤ U) (n : ℕ) (x : Ext.{0} (freeOpen U) ((oPush i).obj G) n) :
    stratRes i G V n (extRes h x) = extRes ((Opens.map i).monotone h) (stratRes i G U n x) := by
  rw [stratRes, stratRes, extPull_extRes, extRes_comp_right]

/-- **Restriction on `H^n(-; i_* G)` is bijective when it is on the stratum.** -/
theorem extRes_push_bijective (hi : IsFiniteClosed i) {V U : Opens X} (h : V ≤ U) (n : ℕ)
    (hZ : Function.Bijective (extRes ((Opens.map i).monotone h) :
      Ext.{0} (freeOpen ((Opens.map i).obj U)) G n → _)) :
    Function.Bijective (extRes h : Ext.{0} (freeOpen U) ((oPush i).obj G) n → _) :=
  (bijective_iff_of_square _ _ _ _ (stratRes_bijective i G hi U n) (stratRes_bijective i G hi V n)
    (stratRes_extRes i G h n)).2 hZ

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
