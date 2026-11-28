module

public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Compact-test mapping objects: evaluation and joint composition

Conventions of `StableAdams.ArithmeticFractureSquare.CompactTest` (test universe `u`): `[A, Z]ₖ = kHom A Z`,
`A ×ₖ T = kProd A T`. This file supplies, without any local compactness:

* `ap f a`, the value of a point `f` of `[A, Z]ₖ` at `a`, and the evaluation
  `ev : A ×ₖ [A, Z]ₖ → Z` (the counit of the exponential law `expEquiv`), with `continuous_ap`
  for continuous families out of a `k`-space;
* the criterion `continuous_toKHom`: a map from a `k`-space `T` into `[A, Z]ₖ` is continuous as
  soon as its adjoint `A ×ₖ T → Z` is;
* **joint composition** `kComp : [A, B]ₖ ×ₖ [B, C]ₖ → [A, C]ₖ`, continuous, adjoint to
  `(a, f, g) ↦ g (f a)`, with the composite `compK f g` of two points.
-/

open Topology Set ContinuousMap

namespace StableAdams.SectionedFibrationClassification

namespace RigidMap

universe u

open StableAdams.ArithmeticFractureSquare.CompactTest

/-! ### Evaluation -/

variable {A B C Z : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace Z]

/-- The value of a point of `[A, Z]ₖ`. -/
def ap (f : kHom.{u} A Z) (a : A) : Z := (WithGeneratedByTopology.equiv f : Hom.{u} A Z) a

lemma ap_injective : Function.Injective (ap (A := A) (Z := Z)) := by
  intro f g h
  apply WithGeneratedByTopology.equiv.injective
  exact ContinuousMapGeneratedBy.ext (funext fun a => congrFun h a)

lemma ext_ap {f g : kHom.{u} A Z} (h : ∀ a, ap f a = ap g a) : f = g :=
  ap_injective (funext h)

/-- The evaluation `A ×ₖ [A, Z]ₖ → Z`: the counit of the compact-test exponential law. -/
def ev : C(kProd.{u} A (kHom.{u} A Z), Z) := expEquiv.symm (ContinuousMap.id _)

lemma ev_apply (a : A) (f : kHom.{u} A Z) : ev (WithGeneratedByTopology.equiv.symm (a, f)) = ap f a := rfl

/-- Evaluation of a continuous family at a continuous family of points, out of a `k`-space. -/
theorem continuous_ap {W : Type*} [TopologicalSpace W] [IsGeneratedBy tests.{u} W] {a : W → A}
    {f : W → kHom.{u} A Z} (ha : Continuous a) (hf : Continuous f) : Continuous fun w => ap (f w) (a w) :=
  ev.continuous.comp (kProdLift.{u} ⟨a, ha⟩ ⟨f, hf⟩).continuous

/-- Adjoint of a continuous map out of `A ×ₖ T`. -/
def curryK {T : Type u} [TopologicalSpace T] [IsGeneratedBy tests.{u} T] (h : C(kProd.{u} A T, Z)) :
    C(T, kHom.{u} A Z) := expEquiv h

lemma ap_curryK {T : Type u} [TopologicalSpace T] [IsGeneratedBy tests.{u} T] (h : C(kProd.{u} A T, Z))
    (t : T) (a : A) : ap (curryK h t) a = h (WithGeneratedByTopology.equiv.symm (a, t)) := rfl

/-- **Maps into `[A, Z]ₖ`**: a map from a `k`-space `T` is continuous if its adjoint is. -/
theorem continuous_toKHom {T : Type u} [TopologicalSpace T] [IsGeneratedBy tests.{u} T]
    (φ : T → kHom.{u} A Z)
    (h : Continuous fun p : kProd.{u} A T =>
      ap (φ (WithGeneratedByTopology.equiv p).2) (WithGeneratedByTopology.equiv p).1) :
    Continuous φ := by
  have : φ = curryK ⟨_, h⟩ := funext fun t => ext_ap fun a => rfl
  rw [this]; exact (curryK _).continuous

/-- Continuity out of a `k`-product is tested on pairs of continuous test families. -/
theorem continuous_of_kProd {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {g : kProd.{u} X Y → Z}
    (hg : ∀ (K : CompHaus.{u}) (x : K → X) (y : K → Y), Continuous x → Continuous y →
      Continuous fun k => g (WithGeneratedByTopology.equiv.symm (x k, y k))) : Continuous g := by
  rw [WithGeneratedByTopology.continuous_from_iff]
  intro K φ
  exact hg K (fun k => (φ k).1) (fun k => (φ k).2) (continuous_fst.comp φ.continuous)
    (continuous_snd.comp φ.continuous)

/-- Test maps into `kX` are the test maps into `X`. -/
lemma continuous_test_kify {X : Type u} [TopologicalSpace X] (K : CompHaus.{u}) {g : K → kify.{u} X}
    (hg : Continuous g) : Continuous (WithGeneratedByTopology.equiv ∘ g) :=
  WithGeneratedByTopology.continuous_equiv.comp hg

/-! ### Joint composition -/

/-- The adjoint of joint composition, `(a, (f, g)) ↦ g (f a)`. -/
def compAdj : C(kProd.{u} A (kProd.{u} (kHom.{u} A B) (kHom.{u} B C)), C) :=
  ⟨fun p => ap (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv p).2).2
      (ap (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv p).2).1
        (WithGeneratedByTopology.equiv p).1), by
    refine continuous_of_kProd fun K x y hx hy => ?_
    have hy' := continuous_test_kify K hy
    exact continuous_ap (continuous_ap hx (continuous_fst.comp hy')) (continuous_snd.comp hy')⟩

/-- **Joint composition** `[A, B]ₖ ×ₖ [B, C]ₖ → [A, C]ₖ`, `(f, g) ↦ g ∘ f`, continuous by the
compact-test exponential law (no local compactness). -/
def kComp : C(kProd.{u} (kHom.{u} A B) (kHom.{u} B C), kHom.{u} A C) := curryK compAdj

lemma ap_kComp (f : kHom.{u} A B) (g : kHom.{u} B C) (a : A) :
    ap (kComp (WithGeneratedByTopology.equiv.symm (f, g))) a = ap g (ap f a) := rfl

/-- Joint composition of continuous families, out of a `k`-space. -/
theorem continuous_comp₂ {W : Type*} [TopologicalSpace W] [IsGeneratedBy tests.{u} W]
    {f : W → kHom.{u} A B} {g : W → kHom.{u} B C} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun w => kComp (WithGeneratedByTopology.equiv.symm (f w, g w)) :=
  kComp.continuous.comp (kProdLift.{u} ⟨f, hf⟩ ⟨g, hg⟩).continuous

/-- A continuous map as a point of `[A, Z]ₖ`. -/
def ofCont (f : C(A, Z)) : kHom.{u} A Z :=
  WithGeneratedByTopology.equiv.symm ⟨f, f.continuous.continuousGeneratedBy⟩

lemma ap_ofCont (f : C(A, Z)) (a : A) : ap (ofCont.{u} f) a = f a := rfl

/-- The composite of two points of mapping objects. -/
def compK (f : kHom.{u} A B) (g : kHom.{u} B C) : kHom.{u} A C :=
  kComp (WithGeneratedByTopology.equiv.symm (f, g))

lemma ap_compK (f : kHom.{u} A B) (g : kHom.{u} B C) (a : A) : ap (compK f g) a = ap g (ap f a) := rfl

end RigidMap

end StableAdams.SectionedFibrationClassification
