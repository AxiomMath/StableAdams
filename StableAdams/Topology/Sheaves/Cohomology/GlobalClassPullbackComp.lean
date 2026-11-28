/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.BaseChangeVanishing
import Mathlib.Tactic.Lemma
import StableAdams.Algebra.Homology.DerivedCategory.Ext.MapExactFunctorComp
import StableAdams.Topology.Sheaves.Cohomology.PullbackComp
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Vanishing of pulled-back global classes is compatible with composition

For a global class `x ∈ Ext^n(ℤ_Z, G)` and maps `h : X ⟶ Y`, `g : Y ⟶ Z`:

* `pullTop_eq_zero_iff`: `pullTop g x = 0 ↔ g^*(x) = 0` (`Ext.mapExactFunctor`);
* **`pullTop_comp_eq_zero_iff`**: `pullTop h (pullTop g x) = 0 ↔ pullTop (h ≫ g) x = 0`. This uses `mapExactFunctor_mapExactFunctor`, `mapExactFunctor_iso` and `pullCompIso`;
* **`pullTop_eq_zero_of_factor`**: if `g' = h ≫ g` and `x` dies along `g`, it dies along `g'`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.EtaleHomotopyType.FiniteAnalytic

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {X Y Z : TopCat.{0}}

/-- `pullTop g x` vanishes iff the plain pullback of `x` does. -/
lemma pullTop_eq_zero_iff (g : Y ⟶ Z) {G : OSh Z} {n : ℕ} (x : Ext.{0} (topFree Z) G n) :
    pullTop g x = 0 ↔ x.mapExactFunctor (oPull g) = 0 := by
  constructor
  · intro h
    rw [mapExactFunctor_eq_of_pullTop, h, Ext.comp_zero]
  · intro h
    rw [pullTop, h, Ext.comp_zero]

/-- Composing with isomorphisms on both sides does not change vanishing. -/
lemma comp_iso_eq_zero_iff {A A' B B' : OSh X} (a : A' ≅ A) (b : B ≅ B') {n : ℕ} (u : Ext.{0} A B n) :
    (Ext.mk₀ a.hom).comp (u.comp (Ext.mk₀ b.hom) (add_zero n)) (zero_add n) = 0 ↔ u = 0 := by
  constructor
  · intro H
    have H1 := congrArg (fun v => (Ext.mk₀ a.inv).comp (v.comp (Ext.mk₀ b.inv) (add_zero n)) (zero_add n)) H
    simp only [Ext.zero_comp, Ext.comp_zero] at H1
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
      Ext.comp_mk₀_id,
      ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp] at H1
    exact H1
  · intro H
    rw [H, Ext.zero_comp, Ext.comp_zero]

/-- **Vanishing is compatible with composition.** -/
theorem pullTop_comp_eq_zero_iff (h : X ⟶ Y) (g : Y ⟶ Z) {G : OSh Z} {n : ℕ} (x : Ext.{0} (topFree Z) G n) :
    pullTop h (pullTop g x) = 0 ↔ pullTop (h ≫ g) x = 0 := by
  rw [pullTop_eq_zero_iff, pullTop_eq_zero_iff, pullTop, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    mapExactFunctor_mapExactFunctor (oPull g) (oPull h) (topFree Z) n G x,
    mapExactFunctor_iso (pullCompIso h g) (topFree Z) n G x,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  exact comp_iso_eq_zero_iff ((oPull h).mapIso (freePullIso g).symm ≪≫ ((pullCompIso h g).app (topFree Z)).symm)
    ((pullCompIso h g).app G) _

/-- **Killing along `g` gives killing along every map factoring through `g`.** -/
theorem pullTop_eq_zero_of_factor {g : Y ⟶ Z} {g' : X ⟶ Z} (h : X ⟶ Y) (hfac : h ≫ g = g') {G : OSh Z} {n : ℕ}
    (x : Ext.{0} (topFree Z) G n) (hx : pullTop g x = 0) : pullTop g' x = 0 := by
  rw [← hfac, ← pullTop_comp_eq_zero_iff, hx, pullTop_eq_zero_iff, Ext.mapExactFunctor_zero]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
