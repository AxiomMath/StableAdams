/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.BaseChangeVanishing
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.DirectImage.BaseChangeDegreeZero
import StableAdams.Algebra.Homology.DerivedCategory.Ext.MapExactFunctorComp
import StableAdams.Algebra.Homology.DerivedCategory.Ext.MapExactFunctorNatTrans
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite base change and the `Ext` comparison, in every degree

For a commutative square `w : f' ≫ g = g' ≫ f` of spaces with `f`, `f'` finite-closed (FA-A):

* **`anExtEquiv_pullTop_bc_deg`**: for every `x ∈ Ext^n(ℤ_Y, f_* F)`, transporting `g^* x` through the FA-B
  base-change morphism `bc` and then to `X'` (FA-A4 `anExtEquiv`) is the pullback along `g'` of the transport of `x`
  to `X`. This extends `anExtEquiv_pullTop_bc` from degree zero to every degree: `x` factors as the unit
  class followed by `f_*` of a class on `f^* ℤ_Y`, and `bc` is natural in exact functors.
* **`pullTop_anExtEquiv_eq_zero_of_bc`**: hence if `x` dies along `g`, its transport dies along `g'`. This is the
  converse of `pullTop_eq_zero_of_bc`, and needs no invertibility of `bc`.
-/
noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian StableAdams.EtaleHomotopyType.FiniteAnalytic
  StableAdams.EtaleHomotopyType.Constructible

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- The pullback of a composite with a degree-zero first factor. -/
lemma pullTop_comp_deg0 {Y Y' : TopCat.{0}} (g : Y' ⟶ Y) {G₀ G : OSh Y} {n : ℕ} (a : Ext.{0} (topFree Y) G₀ 0)
    (v : Ext.{0} G₀ G n) :
    pullTop g (a.comp v (zero_add n)) = (pullTop g a).comp (v.mapExactFunctor (oPull g)) (zero_add n) := by
  rw [pullTop, pullTop, Ext.mapExactFunctor_comp, Ext.comp_assoc_of_second_deg_zero]

variable {X Y X' Y' : TopCat.{0}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- `anExtEquiv` of a degree-zero class followed by a pushed-forward class. -/
lemma anExtEquiv_comp_push (hf' : IsFiniteClosed f') [PreservesFiniteLimits (oPush f')]
    [PreservesFiniteColimits (oPush f')] {G₀ G : OSh X'} {n : ℕ}
    (u : Ext.{0} (topFree Y') ((oPush f').obj G₀) 0) (v : Ext.{0} G₀ G n) :
    anExtEquiv f' hf' G n (u.comp (v.mapExactFunctor (oPush f')) (zero_add n)) =
      (anExtEquiv f' hf' G₀ 0 u).comp v (zero_add n) := by
  apply (anExtEquiv f' hf' G n).symm.injective
  rw [AddEquiv.symm_apply_apply, anExtEquiv_symm_apply, extAdjHom_apply,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mapExactFunctor_comp, ← Ext.comp_assoc_of_second_deg_zero]
  congr 1
  have h := congrArg (fun e => e) (anExtEquiv_symm_apply f' hf' G₀ 0 (anExtEquiv f' hf' G₀ 0 u))
  rw [AddEquiv.symm_apply_apply, extAdjHom_apply] at h
  exact h

/-- The FA-A4 transport of the unit class. -/
lemma anExtEquiv_unit_class (hf : IsFiniteClosed f) :
    anExtEquiv f hf ((oPull f).obj (topFree Y)) 0 (Ext.mk₀ ((oAdj f).unit.app (topFree Y))) =
      Ext.mk₀ (freePullIso f).inv := by
  have := preservesFiniteLimits_pushforward f hf
  have := preservesFiniteColimits_pushforward f hf
  apply (anExtEquiv f hf _ 0).symm.injective
  rw [AddEquiv.symm_apply_apply, anExtEquiv_symm_apply, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, extAdjHom_mk₀]
  rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
  exact congrArg Ext.mk₀ (Category.comp_id _).symm

variable (w : f' ≫ g = g' ≫ f)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits in
/-- **Finite base change commutes with `anExtEquiv`, in every degree.** -/
theorem anExtEquiv_pullTop_bc_deg (hf : IsFiniteClosed f) (hf' : IsFiniteClosed f') (F : OSh X) {n : ℕ}
    (x : Ext.{0} (topFree Y) ((oPush f).obj F) n) :
    anExtEquiv f' hf' ((oPull g').obj F) n ((pullTop g x).comp (Ext.mk₀ ((bc w).app F)) (add_zero n)) =
      pullTop g' (anExtEquiv f hf F n x) := by
  have := preservesFiniteLimits_pushforward f hf
  have := preservesFiniteColimits_pushforward f hf
  have := preservesFiniteLimits_pushforward f' hf'
  have := preservesFiniteColimits_pushforward f' hf'
  set y := anExtEquiv f hf F n x with hy
  have hx : x = (anExtEquiv f hf F n).symm y := by rw [hy, AddEquiv.symm_apply_apply]
  let F₀ := (oPull f).obj (topFree Y)
  let z : Ext.{0} F₀ F n := (Ext.mk₀ (freePullIso f).hom).comp y (zero_add n)
  have hxz : x = (Ext.mk₀ ((oAdj f).unit.app (topFree Y))).comp (z.mapExactFunctor (oPush f)) (zero_add n) := by
    rw [hx, anExtEquiv_symm_apply]
    rfl
  have hnat := mapExactFunctor_natTrans (bc w) n z
  rw [← mapExactFunctor_mapExactFunctor (oPull g') (oPush f'),
    ← mapExactFunctor_mapExactFunctor (oPush f) (oPull g)] at hnat
  have e1 : (pullTop g x).comp (Ext.mk₀ ((bc w).app F)) (add_zero n) =
      ((pullTop g (Ext.mk₀ ((oAdj f).unit.app (topFree Y)))).comp (Ext.mk₀ ((bc w).app F₀)) (add_zero 0)).comp
        ((z.mapExactFunctor (oPull g')).mapExactFunctor (oPush f')) (zero_add n) := by
    rw [hxz, pullTop_comp_deg0, Ext.comp_assoc_of_third_deg_zero, hnat, Ext.comp_assoc_of_second_deg_zero]
  rw [e1, anExtEquiv_comp_push, anExtEquiv_pullTop_bc w hf hf' F₀, anExtEquiv_unit_class,
    ← pullTop_comp_deg0]
  change pullTop g' ((Ext.mk₀ (freePullIso f).inv).comp ((Ext.mk₀ (freePullIso f).hom).comp y (zero_add n))
    (zero_add n)) = pullTop g' y
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp]

include w in
/-- **Killing transfers back through an invertible finite base change.** -/
theorem pullTop_anExtEquiv_eq_zero_of_bc (hf : IsFiniteClosed f) (hf' : IsFiniteClosed f') (F : OSh X) {n : ℕ}
    (x : Ext.{0} (topFree Y) ((oPush f).obj F) n) (h : pullTop g x = 0) :
    pullTop g' (anExtEquiv f hf F n x) = 0 := by
  rw [← anExtEquiv_pullTop_bc_deg w hf hf' F x, h, Ext.zero_comp, map_zero]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
