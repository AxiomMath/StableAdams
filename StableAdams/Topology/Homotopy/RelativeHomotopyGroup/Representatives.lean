/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.RelGenLoop
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy StableAdams.CubicalRelativeHomotopy
namespace StableAdams.CubicalRelativeHomotopy.RelHomotopyGroup
variable {n : ℕ} {X : Type*} [TopologicalSpace X] {A : Set X} {a : A}

/-- A generalized loop in `X` based at `a`, viewed as a relative generalized loop; this is the
map on representatives underlying `RelHomotopyGroup.jStar`. -/
def jStarGen (f : Ω^ (Fin n) X (a : X)) : RelGenLoop n X A a :=
  ⟨f, fun y hy ↦ Set.mem_of_eq_of_mem (f.property y hy) (Subtype.coe_prop a),
    fun y hy ↦ f.property y ((Cube.boundaryJar_subset_boundary n) hy)⟩

@[simp]
lemma jStarGen_apply (f : Ω^ (Fin n) X (a : X)) (y : I^ Fin n) :
    (jStarGen (A := A) f).val y = f y := rfl

lemma jStar_mk (f : Ω^ (Fin n) X (a : X)) :
    jStar n X A a ⟦f⟧ = (⟦jStarGen f⟧ : π_rel n X A a) := rfl

/-- The restriction of a relative generalized loop to the top face of the cube; this is the map
on representatives underlying `RelHomotopyGroup.bd`. -/
def bdGen (f : RelGenLoop (n + 1) X A a) : Ω^ (Fin n) A a :=
  ⟨⟨fun y ↦ ⟨f.val (Cube.inclToTop y), f.property.left _ (Cube.inclToTop.mem_boundary y)⟩,
      Continuous.subtype_mk (f.val.continuous_toFun.comp Cube.inclToTop.continuous) _⟩,
    fun _ hy ↦ Subtype.ext <| f.property.right _ (Cube.inclToTop.mem_boundaryJar_of hy)⟩

@[simp]
lemma bdGen_apply (f : RelGenLoop (n + 1) X A a) (z : I^ Fin n) :
    ((bdGen f z : A) : X) = f.val (Cube.inclToTop z) := rfl

lemma bd_mk (f : RelGenLoop (n + 1) X A a) :
    bd n X A a ⟦f⟧ = (⟦bdGen f⟧ : π_ n A a) := rfl


end StableAdams.CubicalRelativeHomotopy.RelHomotopyGroup
