/-
Copyright (c) 2026 Jiazhen Xia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiazhen Xia

Adapted from https://github.com/jzxia/WhiteheadTheorem (Apache 2.0), by way of
https://github.com/Vilin97/lean-pool.
-/

module

public import StableAdams.Topology.Homotopy.Cube.OpenBox.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy StableAdams.CubicalRelativeHomotopy
namespace StableAdams.CubicalRelativeHomotopy

/-- relative generalized loops -/
def RelGenLoop (n : ℕ) (X : Type*) [TopologicalSpace X] (A : Set X) (a : A) :
    Set C(I^ Fin n, X) :=
  {f | (∀ y ∈ ∂I^n, f y ∈ A) ∧ ∀ y ∈ ⊔I^n, f y = a}


namespace RelGenLoop

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {A : Set X} {a : A}

/-- The constant `RelGenLoop` at `a`. -/
def const : RelGenLoop n X A a :=
  ⟨ContinuousMap.const (I^ Fin n) a, ⟨by simp, by simp⟩⟩

instance inhabited : Inhabited (RelGenLoop n X A a) :=
  ⟨const⟩

/-- A homotopy between two relative generalized loops.
The intermediate maps of the homotopy always send `∂I^n` into `A ⊆ X` and `⊔I^n` to `a ∈ A`. -/
abbrev Homotopic (f g : RelGenLoop n X A a) : Prop :=
  ContinuousMap.HomotopicWith f g fun f ↦ f ∈ RelGenLoop n X A a

namespace Homotopic

lemma refl {f : RelGenLoop n X A a} : Homotopic f f :=
  ContinuousMap.HomotopicWith.refl f.val f.property

lemma symm {f g : RelGenLoop n X A a} (H : Homotopic f g) : Homotopic g f :=
  ContinuousMap.HomotopicWith.symm H

lemma trans {f g h : RelGenLoop n X A a}
    (H : Homotopic f g) (G : Homotopic g h) : Homotopic f h :=
  ContinuousMap.HomotopicWith.trans H G

/-- `RelGenLoop.Homotopic` is an equivalence relationship. -/
theorem equiv : Equivalence (@Homotopic n X _ A a) :=
  ⟨@refl n X _ A a, @symm n X _ A a, @trans n X _ A a⟩

instance setoid (n : ℕ) (X : Type*) [TopologicalSpace X] (A : Set X) (a : A) :
    Setoid (RelGenLoop n X A a) :=
  ⟨@Homotopic n X _ A a, @equiv n X _ A a⟩

end Homotopic

end RelGenLoop


/-- We have defined relative homotopy "groups" as mere sets.
The group structure is not needed for the Whitehead theorem. -/
def RelHomotopyGroup (n : ℕ) (X : Type*) [TopologicalSpace X] (A : Set X) (a : A) :=
  Quotient (RelGenLoop.Homotopic.setoid n X A a)

-- scoped[StableAdams.CubicalRelativeHomotopy] notation "π_" => RelHomotopyGroup
/-- `«termπ_rel»` -/
scoped[StableAdams.CubicalRelativeHomotopy] notation "π_rel" => RelHomotopyGroup   -- U+FE4D Dashed Low Line

instance RelHomotopyGroup.inhabited {n : ℕ} {X : Type*} [TopologicalSpace X] {A : Set X} {a : A} :
    Inhabited (RelHomotopyGroup n X A a) :=
  inferInstanceAs <| Inhabited <| Quotient (RelGenLoop.Homotopic.setoid n X A a)


namespace RelHomotopyGroup

variable (n : ℕ) (X : Type*) [TopologicalSpace X] (A : Set X) (a : A)

/-- `jStar'` -/
def jStar' (f : Ω^ (Fin n) X a) : π_rel n X A a :=
  Quotient.mk _ ⟨f,
    ⟨fun y hy ↦ Set.mem_of_eq_of_mem (f.property y hy) (Subtype.coe_prop a),
      fun y hy ↦ f.property y <| (Cube.boundaryJar_subset_boundary n) hy ⟩ ⟩

/-- The inclusion map $j_*$ (of pointed sets) from πₙ(A, a) to πₙ(X, A, a) -/
def jStar : π_ n X a → π_rel n X A a :=
  Quotient.lift (jStar' n X A a) fun f g H ↦
    Quotient.sound <| Nonempty.intro
      { toHomotopy := H.some.toHomotopy
        prop' t :=
          ⟨fun y hy ↦ by
            have := H.some.prop' t y hy
            simp only [GenLoop.coe_coe, ContinuousMap.toFun_eq_coe,
              ContinuousMap.Homotopy.coe_toContinuousMap,
              ContinuousMap.HomotopyWith.coe_toHomotopy, ContinuousMap.coe_mk] at this ⊢
            rw [this]
            exact Set.mem_of_eq_of_mem (f.property y hy) (Subtype.coe_prop a),
          fun y hy ↦ by
            have hy' := (Cube.boundaryJar_subset_boundary n) hy
            have := H.some.prop' t y hy'
            simp only [GenLoop.coe_coe, ContinuousMap.toFun_eq_coe,
              ContinuousMap.Homotopy.coe_toContinuousMap,
              ContinuousMap.HomotopyWith.coe_toHomotopy, ContinuousMap.coe_mk] at this ⊢
            rw [this]
            exact f.property y hy' ⟩ }

/-- Restrict `f : C(I^ Fin (n + 1), X)` to the top face
(where the last coordinate equals `1`). -/
def bd' (f : RelGenLoop (n + 1) X A a) : π_ n A a :=
  Quotient.mk _
    ⟨ { toFun y := ⟨ (f ∘ Cube.inclToTop) y,
          f.property.left _ ⟨Fin.last _, by right; simp [Cube.splitAtLast, Cube.inclToTop]⟩ ⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact f.val.continuous_toFun.comp Cube.inclToTop.continuous },
      fun y hy ↦ by
        apply Subtype.ext
        apply f.property.right _
        simp only [Cube.inclToTop, ContinuousMap.coe_mk]
        exact Cube.inclToTop.mem_boundaryJar_of hy ⟩

/-- The boundary map $∂$ (of pointed sets) from πₙ₊₁(X, A, a) to πₙ(A, a) -/
def bd : π_rel (n + 1) X A a → π_ n A a :=
  Quotient.lift (bd' n X A a) fun f g H ↦ Quotient.sound <| Nonempty.intro
    { toFun ty :=
        ⟨H.some.toHomotopy.comp (ContinuousMap.Homotopy.refl Cube.inclToTop) ty,
          by apply H.some.prop' ty.1 |>.left; exact Cube.inclToTop.mem_boundary _ ⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        apply ContinuousMapClass.map_continuous
      map_zero_left := by simp only [ContinuousMap.Homotopy.apply_zero, ContinuousMap.comp_apply,
        Function.comp_apply, ContinuousMap.coe_mk, implies_true]
      map_one_left := by simp only [ContinuousMap.Homotopy.apply_one, ContinuousMap.comp_apply,
        Function.comp_apply, ContinuousMap.coe_mk, implies_true]
      prop' t y hy := by
        simp only [ContinuousMap.Homotopy.comp_apply, ContinuousMap.Homotopy.refl_apply,
          ContinuousMap.HomotopyWith.coe_toHomotopy, ContinuousMap.coe_mk, Function.comp_apply,
          Subtype.mk.injEq]
        have hjar := H.some.prop' t |>.right _ (Cube.inclToTop.mem_boundaryJar_of hy)
        rw [f.property.right _ (Cube.inclToTop.mem_boundaryJar_of hy)]
        exact hjar }



end RelHomotopyGroup
end StableAdams.CubicalRelativeHomotopy
