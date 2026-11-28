module

public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of cubical homotopy groups

Mathlib's `HomotopyGroup N X x` (classes of `GenLoop`s, i.e. maps from the cube `I^N`
sending `Cube.boundary N` to `x`) currently lacks functoriality in the space `X`.
This file provides it:

* `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.genLoopMap`: postcomposition of a generalized loop with a based map;
* `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.homotopyGroupMap`: the induced map on homotopy groups;
* `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.homotopyGroupMapMulHom`: the induced group homomorphism
  (for `[DecidableEq N] [Nonempty N]`);
* `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.homotopyGroupMap_id`: the identity
  induces the identity;
* `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.homotopyGroupMap_eq_of_homotopicRel`: maps homotopic rel the basepoint
  induce equal maps;
* `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.homotopyGroupMulEquiv`: a based homeomorphism induces a group
  isomorphism.
-/

noncomputable section

open scoped Topology unitInterval
open Topology.Homotopy ContinuousMap

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {N X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

/-- Postcomposition of a generalized loop with a continuous map sending basepoint to
basepoint. -/
def genLoopMap (f : C(X, Y)) (hf : f x = y) (p : Ω^ N X x) : Ω^ N Y y :=
  ⟨f.comp p.1, fun t ht => by
    rw [ContinuousMap.comp_apply, p.2 t ht, hf]⟩

@[simp]
theorem genLoopMap_apply (f : C(X, Y)) (hf : f x = y) (p : Ω^ N X x) (t : I^N) :
    genLoopMap f hf p t = f (p t) :=
  rfl

@[simp]
theorem genLoopMap_const (f : C(X, Y)) (hf : f x = y) :
    genLoopMap (N := N) f hf GenLoop.const = GenLoop.const := by
  ext t
  simp [hf]

theorem genLoopMap_id (p : Ω^ N X x) : genLoopMap (ContinuousMap.id X) rfl p = p := by
  ext t
  rfl

theorem genLoopMap_homotopic (f : C(X, Y)) (hf : f x = y) {p q : Ω^ N X x}
    (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (genLoopMap f hf p) (genLoopMap f hf q) :=
  ContinuousMap.HomotopicRel.comp_continuousMap h f

/-- Postcomposition commutes with concatenation of generalized loops. -/
theorem genLoopMap_transAt [DecidableEq N] (i : N) (f : C(X, Y)) (hf : f x = y)
    (p q : Ω^ N X x) :
    genLoopMap f hf (GenLoop.transAt i p q) =
      GenLoop.transAt i (genLoopMap f hf p) (genLoopMap f hf q) := by
  ext t
  show f (GenLoop.transAt i p q t) = GenLoop.transAt i _ _ t
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

/-- The map on homotopy groups induced by a based continuous map. -/
def homotopyGroupMap (f : C(X, Y)) (hf : f x = y) :
    HomotopyGroup N X x → HomotopyGroup N Y y :=
  Quotient.map (genLoopMap f hf) fun _ _ h => genLoopMap_homotopic f hf h

@[simp]
theorem homotopyGroupMap_mk (f : C(X, Y)) (hf : f x = y) (p : Ω^ N X x) :
    homotopyGroupMap f hf (⟦p⟧ : HomotopyGroup N X x) = ⟦genLoopMap f hf p⟧ :=
  rfl

theorem homotopyGroupMap_id (a : HomotopyGroup N X x) :
    homotopyGroupMap (ContinuousMap.id X) rfl a = a := by
  induction a using Quotient.inductionOn with
  | h p => exact congrArg (Quotient.mk _) (genLoopMap_id p)

/-- The group homomorphism on homotopy groups induced by a based continuous map. -/
def homotopyGroupMapMulHom [DecidableEq N] [Nonempty N] (f : C(X, Y)) (hf : f x = y) :
    HomotopyGroup N X x →* HomotopyGroup N Y y where
  toFun := homotopyGroupMap f hf
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def, homotopyGroupMap_mk,
      genLoopMap_const]
  map_mul' a b := by
    induction a using Quotient.inductionOn with
    | h p =>
      induction b using Quotient.inductionOn with
      | h q =>
        simp only [HomotopyGroup.mul_spec (i := Classical.arbitrary N),
          homotopyGroupMap_mk, genLoopMap_transAt]
        rfl

@[simp]
theorem homotopyGroupMapMulHom_apply [DecidableEq N] [Nonempty N] (f : C(X, Y)) (hf : f x = y)
    (a : HomotopyGroup N X x) :
    homotopyGroupMapMulHom f hf a = homotopyGroupMap f hf a :=
  rfl

/-- Whiskering: a homotopy rel the basepoint between `f` and `g` yields, after
postcomposition with a generalized loop, a homotopy rel the cube boundary. -/
theorem genLoopMap_homotopic_of_homotopicRel (f g : C(X, Y)) (hf : f x = y) (hg : g x = y)
    (H : f.HomotopicRel g {x}) (p : Ω^ N X x) :
    GenLoop.Homotopic (genLoopMap f hf p) (genLoopMap g hg p) := by
  obtain ⟨H⟩ := H
  refine ⟨⟨H.toHomotopy.compContinuousMap p.1, fun s t ht => ?_⟩⟩
  have hpt : p.1 t ∈ ({x} : Set X) := Set.mem_singleton_iff.mpr (p.2 t ht)
  exact H.eq_fst s hpt

/-- Maps homotopic rel the basepoint induce the same map on homotopy groups. -/
theorem homotopyGroupMap_eq_of_homotopicRel (f g : C(X, Y)) (hf : f x = y) (hg : g x = y)
    (H : f.HomotopicRel g {x}) :
    homotopyGroupMap (N := N) f hf = homotopyGroupMap g hg := by
  funext a
  induction a using Quotient.inductionOn with
  | h p => exact Quotient.sound (genLoopMap_homotopic_of_homotopicRel f g hf hg H p)

/-- A based homeomorphism induces an isomorphism of homotopy groups. -/
def homotopyGroupMulEquiv [DecidableEq N] [Nonempty N] (e : X ≃ₜ Y) (he : e x = y) :
    HomotopyGroup N X x ≃* HomotopyGroup N Y y where
  toFun := homotopyGroupMap (e : C(X, Y)) he
  invFun := homotopyGroupMap (e.symm : C(Y, X)) (by rw [← he]; exact e.symm_apply_apply x)
  left_inv a := by
    induction a using Quotient.inductionOn with
    | h p =>
      rw [homotopyGroupMap_mk, homotopyGroupMap_mk]
      exact congrArg (Quotient.mk _) (by ext t; exact e.symm_apply_apply (p t))
  right_inv a := by
    induction a using Quotient.inductionOn with
    | h p =>
      rw [homotopyGroupMap_mk, homotopyGroupMap_mk]
      exact congrArg (Quotient.mk _) (by ext t; exact e.apply_symm_apply (p t))
  map_mul' a b := (homotopyGroupMapMulHom (e : C(X, Y)) he).map_mul a b

@[simp]
theorem homotopyGroupMulEquiv_apply [DecidableEq N] [Nonempty N] (e : X ≃ₜ Y) (he : e x = y)
    (a : HomotopyGroup N X x) :
    homotopyGroupMulEquiv e he a = homotopyGroupMap (e : C(X, Y)) he a :=
  rfl

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
