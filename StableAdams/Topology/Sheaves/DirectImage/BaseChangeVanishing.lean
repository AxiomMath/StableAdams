/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import StableAdams.Topology.Sheaves.DirectImage.BaseChange
import Mathlib.Tactic.Lemma
import StableAdams.Algebra.Homology.DerivedCategory.Ext.MapExactFunctorComp
import StableAdams.Algebra.Homology.DerivedCategory.Ext.MapExactFunctorNatTrans
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transfer of killing through finite base change

For a commutative square `w : f' ≫ g = g' ≫ f` of spaces with `f`, `f'` finite-closed and a sheaf `F` on `X`
with invertible base-change morphism `bc : g^* f_* F ⟶ f'_* g'^* F`:

* `pullTop g x = ℤ_{Y'} ≅ g^* ℤ_Y ⟶ g^*(x)`: the pullback of a global class `x ∈ Ext^n(ℤ_Y, G)` along `g`;
* **`pullTop_eq_zero_of_bc`**: for `x ∈ Ext^n(ℤ_Y, f_* F)`, if the corresponding class `anExtEquiv f x` of
  `Ext^n(ℤ_X, F)` dies after pullback along `g'`, then `x` dies after pullback along `g`.

The proof writes `x = η · f_*(fpi · y)` (`anExtEquiv`). It moves `g^*` past `f_*` with the naturality of `bc`
in the exact functors (`mapExactFunctor_natTrans`), so that `g'^*(y) = 0` kills it, and then cancels the
invertible `bc`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian StableAdams.EtaleHomotopyType.FiniteAnalytic

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- The pullback of a global class along a map. -/
def pullTop {Y Y' : TopCat.{0}} (g : Y' ⟶ Y) {G : OSh Y} {n : ℕ} (x : Ext.{0} (topFree Y) G n) :
    Ext.{0} (topFree Y') ((oPull g).obj G) n :=
  (Ext.mk₀ (freePullIso g).inv).comp (x.mapExactFunctor (oPull g)) (zero_add n)

lemma mapExactFunctor_eq_of_pullTop {Y Y' : TopCat.{0}} (g : Y' ⟶ Y) {G : OSh Y} {n : ℕ}
    (x : Ext.{0} (topFree Y) G n) :
    x.mapExactFunctor (oPull g) = (Ext.mk₀ (freePullIso g).hom).comp (pullTop g x) (zero_add n) := by
  rw [pullTop, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp]

variable {X Y X' Y' : TopCat.{0}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  (w : f' ≫ g = g' ≫ f)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits in
/-- **Killing transfers through an invertible finite base change.** -/
theorem pullTop_eq_zero_of_bc (hf : IsFiniteClosed f) (hf' : IsFiniteClosed f') (F : OSh X)
    [IsIso ((bc w).app F)] {n : ℕ} (x : Ext.{0} (topFree Y) ((oPush f).obj F) n)
    (h : pullTop g' (anExtEquiv f hf F n x) = 0) : pullTop g x = 0 := by
  have := preservesFiniteLimits_pushforward f hf
  have := preservesFiniteColimits_pushforward f hf
  have := preservesFiniteLimits_pushforward f' hf'
  have := preservesFiniteColimits_pushforward f' hf'
  set y := anExtEquiv f hf F n x with hy
  have hx : x = (anExtEquiv f hf F n).symm y := by rw [hy, AddEquiv.symm_apply_apply]
  let z : Ext.{0} ((oPull f).obj (topFree Y)) F n := (Ext.mk₀ (freePullIso f).hom).comp y (zero_add n)
  have hxz : x = (Ext.mk₀ ((oAdj f).unit.app (topFree Y))).comp (z.mapExactFunctor (oPush f)) (zero_add n) := by
    rw [hx, anExtEquiv_symm_apply]
    rfl
  -- `g'^*(y) = 0`, hence `g'^*(z) = 0`
  have hy0 : y.mapExactFunctor (oPull g') = 0 := by
    rw [mapExactFunctor_eq_of_pullTop, h, Ext.comp_zero]
  have hz0 : z.mapExactFunctor (oPull g') = 0 := by
    change ((Ext.mk₀ (freePullIso f).hom).comp y (zero_add n)).mapExactFunctor (oPull g') = 0
    rw [Ext.mapExactFunctor_comp, hy0, Ext.comp_zero]
  -- the pulled-back class composed with `bc` vanishes
  have key : (pullTop g x).comp (Ext.mk₀ ((bc w).app F)) (add_zero n) = 0 := by
    have hnat := mapExactFunctor_natTrans (bc w) n z
    rw [← mapExactFunctor_mapExactFunctor (oPull g') (oPush f'), hz0, Ext.mapExactFunctor_zero,
      Ext.comp_zero, ← mapExactFunctor_mapExactFunctor (oPush f) (oPull g)] at hnat
    rw [pullTop, hxz, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, hnat, Ext.comp_zero, Ext.comp_zero]
  have hcancel := congrArg (fun u => u.comp (Ext.mk₀ (inv ((bc w).app F))) (add_zero n)) key
  simp only [Ext.zero_comp] at hcancel
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id] at hcancel
  exact hcancel

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
