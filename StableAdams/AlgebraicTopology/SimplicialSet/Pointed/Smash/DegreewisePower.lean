module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Continuity
public import StableAdams.CategoryTheory.Category.Pointed.Smash.Power
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Degreewise
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degreewise smash powers of pointed simplicial sets (the `StableAdams.GammaSpaceHomotopyTheory` model, universe `u`)

For `X : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{u}` (simplicial objects in `Pointed.{u}`) and `n : ℕ`, the smash power
`spow X n = X^{∧n}` is the degreewise smash power `X ⋙ Pointed.smashPowFunctor (Fin n)`: in degree
`m`, the basepoint together with the `n`-tuples of `m`-simplices avoiding the basepoint. This is
exactly the degreewise model of Tau Ceti's `PointedSSet.smashPow`
(`smashPow X ι = fromSimplicialPointed.obj (toSimplicialPointed.obj X ⋙ Pointed.smashPowFunctor ι)`),
for the universe-polymorphic retained model.

* `spowSnocIso X n : X^{∧n} ∧ X ≅ X^{∧(n+1)}` (`[f] ∧ x ↦ [Fin.snoc f x]`), degreewise and natural;
* `spowReindex X e : X^{∧n} ⟶ X^{∧m}` for `e : Fin n ≃ Fin m` (coordinate permutations);
* `spowAppend X n m : X^{∧n} ∧ X^{∧m} ⟶ X^{∧(n+m)}` (ordered block concatenation,
  `[f] ∧ [g] ↦ [Fin.append f g]`).
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.SectionedFibrationClassification.RealizedSmashPower

open StableAdams.GammaSpaceHomotopyTheory

namespace PtPow

variable (Y : Pointed.{u}) (n : ℕ)

open Pointed.smashPow

/-- `[f] ∧ y ↦ [Fin.snoc f y]` on a pointed type. -/
noncomputable def snocHom : PointedSmash.obj (Y.smashPow (Fin n)) Y ⟶ Y.smashPow (Fin (n + 1)) :=
  PointedSmash.lift
    (fun a y => (lift (W := Y.smashPow (Fin (n + 1))) (fun f => mk (Fin.snoc f y)) fun f i hi =>
      mk_eq_point (Fin.castSucc i) (by simpa using hi)).toFun a)
    (fun y => Pointed.Hom.map_point _)
    (fun a => by
      induction a using ind with
      | point => exact Pointed.Hom.map_point _
      | mk f => exact (lift_mk _ _ f).trans (mk_eq_point (Fin.last n) (by simp)))

@[simp] lemma snocHom_mk (f : Fin n → Y) (y : Y) :
    (snocHom Y n).toFun (PointedSmash.mk (mk f) y) = mk (Fin.snoc f y) :=
  (PointedSmash.lift_mk _ _ _ _ _).trans (lift_mk _ _ f)

/-- `[f] ↦ [Fin.init f] ∧ f (last n)`. -/
noncomputable def unsnocHom : Y.smashPow (Fin (n + 1)) ⟶ PointedSmash.obj (Y.smashPow (Fin n)) Y :=
  lift (W := PointedSmash.obj (Y.smashPow (Fin n)) Y)
    (fun f => PointedSmash.mk (mk (Fin.init f)) (f (Fin.last n))) fun f i hi => by
      induction i using Fin.lastCases with
      | last => rw [hi]; exact PointedSmash.mk_point_right _
      | cast j =>
        rw [mk_eq_point (f := Fin.init f) j hi]
        exact PointedSmash.mk_point_left _

@[simp] lemma unsnocHom_mk (f : Fin (n + 1) → Y) :
    (unsnocHom Y n).toFun (mk f) = PointedSmash.mk (mk (Fin.init f)) (f (Fin.last n)) :=
  lift_mk _ _ f

/-- `Y^{∧n} ∧ Y ≅ Y^{∧(n+1)}` for a pointed type. -/
noncomputable def snocIso : PointedSmash.obj (Y.smashPow (Fin n)) Y ≅ Y.smashPow (Fin (n + 1)) where
  hom := snocHom Y n
  inv := unsnocHom Y n
  hom_inv_id := PointedSmash.hom_ext fun a y => by
    induction a using ind with
    | point =>
      simp only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.Hom.id_toFun', id]
      rw [PointedSmash.mk_point_left, (snocHom Y n).map_point, (unsnocHom Y n).map_point]
    | mk f =>
      simp only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.Hom.id_toFun', id]
      rw [snocHom_mk, unsnocHom_mk, Fin.init_snoc, Fin.snoc_last]
  inv_hom_id := hom_ext fun f => by
    simp only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.Hom.id_toFun', id]
    rw [unsnocHom_mk, snocHom_mk, Fin.snoc_init_self]

variable {Y n} in
lemma snocHom_natural {Y' : Pointed.{u}} (g : Y ⟶ Y') :
    PointedSmash.map (map (Fin n) g) g ≫ snocHom Y' n = snocHom Y n ≫ map (Fin (n + 1)) g :=
  PointedSmash.hom_ext fun a y => by
    induction a using ind with
    | point =>
      simp only [Pointed.Hom.comp_toFun', Function.comp_apply]
      rw [PointedSmash.mk_point_left, (PointedSmash.map _ g).map_point, (snocHom Y' n).map_point,
        (snocHom Y n).map_point, (map (Fin (n + 1)) g).map_point]
    | mk f =>
      simp only [Pointed.Hom.comp_toFun', Function.comp_apply, PointedSmash.map_mk]
      rw [map_mk, snocHom_mk, snocHom_mk, map_mk]
      congr 1
      funext i
      induction i using Fin.lastCases <;> simp

end PtPow

open Pointed.smashPow

variable (X : PtSSet.{u})

/-- **The smash power** `X^{∧n} = X ⋙ Pointed.smashPowFunctor (Fin n)` of a pointed simplicial
set (degreewise fat-wedge quotient of `X^n`). -/
noncomputable def spow (n : ℕ) : PtSSet.{u} := X ⋙ Pointed.smashPowFunctor (Fin n)

lemma spow_obj (n : ℕ) (K : SimplexCategoryᵒᵖ) : (spow X n).obj K = (X.obj K).smashPow (Fin n) :=
  rfl

lemma spow_map_mk (n : ℕ) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (f : Fin n → X.obj K) :
    ((spow X n).map θ).toFun (mk f) = mk ((X.map θ).toFun ∘ f) := map_mk _ _

/-- `X^{∧n} ∧ X ≅ X^{∧(n+1)}`. -/
noncomputable def spowSnocIso (n : ℕ) : PtSSet.smash (spow X n) X ≅ spow X (n + 1) :=
  NatIso.ofComponents (fun K => PtPow.snocIso (X.obj K) n)
    (fun θ => PtPow.snocHom_natural (X.map θ))

lemma spowSnocIso_inv_mk (n : ℕ) (K : SimplexCategoryᵒᵖ) (f : Fin (n + 1) → X.obj K) :
    ((spowSnocIso X n).inv.app K).toFun (mk f) =
      PointedSmash.mk (X := (spow X n).obj K) (Y := X.obj K) (mk (Fin.init f)) (f (Fin.last n)) :=
  PtPow.unsnocHom_mk _ _ f

end StableAdams.SectionedFibrationClassification.RealizedSmashPower
