module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Cofibration.PointNDR
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Closed homotopy extension at points of Euclidean pieces
-/

open Set Topology unitInterval

namespace StableAdams.AlgebraicPermutativeCategories

universe w

/-- The point inclusion `{x} ↪ X` is closed and has the homotopy extension property for maps into
every space of universe `w`. -/
def PointHEP (X : Type*) [TopologicalSpace X] (x : X) : Prop :=
  IsClosed ({x} : Set X) ∧ ∀ (Y : Type w) [TopologicalSpace Y] (f : C(X, Y)) (H : C(I, Y)), H 0 = f x →
    ∃ G : C(X × I, Y), (∀ y, G (y, 0) = f y) ∧ ∀ t, G (x, t) = H t

namespace PointHEP

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- Point cofibrations are invariant under homeomorphisms. -/
lemma of_homeomorph (e : X ≃ₜ Z) {x : X} (h : PointHEP.{w} Z (e x)) : PointHEP.{w} X x := by
  refine ⟨?_, fun Y _ f H h0 => ?_⟩
  · have : ({x} : Set X) = e ⁻¹' {e x} := by ext; simp
    rw [this]; exact h.1.preimage e.continuous
  · obtain ⟨G, hG0, hGx⟩ := h.2 Y (f.comp e.symm) H (by simpa using h0)
    refine ⟨G.comp ((e : C(X, Z)).prodMap (ContinuousMap.id I)), fun y => ?_, fun t => ?_⟩
    · simpa using hG0 (e y)
    · simpa using hGx t

/-- Points of open subsets of real normed spaces. -/
lemma of_isOpen {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V} (hU : IsOpen U) {a : V}
    (ha : a ∈ U) : PointHEP.{w} U ⟨a, ha⟩ :=
  ⟨(PointNDR.point_closed_hep.{_, 0} hU ha).1, fun _ _ f H h0 => (PointNDR.point_closed_hep.{_, w} hU ha).2 f H h0⟩

/-- Points of spaces openly embedded in real normed spaces. -/
lemma of_isOpenEmbedding {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : Z → V}
    (he : IsOpenEmbedding e) (z : Z) : PointHEP.{w} Z z :=
  of_homeomorph he.isEmbedding.toHomeomorph (of_isOpen he.isOpen_range (mem_range_self z))

/-- Point cofibrations extend from a clopen piece: if `j : Z → X` is an open embedding with closed
range, a point cofibration at `z` gives one at `j z`. -/
lemma of_clopen (j : Z → X) (hj : IsOpenEmbedding j) (hc : IsClosed (range j)) {z : Z}
    (h : PointHEP.{w} Z z) : PointHEP.{w} X (j z) := by
  classical
  have hce : IsClosedEmbedding j := ⟨hj.isEmbedding, hc⟩
  refine ⟨?_, fun Y _ f H h0 => ?_⟩
  · rw [← image_singleton]; exact hce.isClosedMap _ h.1
  let k : range j ≃ₜ Z := hj.isEmbedding.toHomeomorph.symm
  have hk : ∀ y : Z, k ⟨j y, mem_range_self y⟩ = y := fun y =>
    hj.isEmbedding.toHomeomorph.symm_apply_apply y
  have hjk : ∀ (y : X) (hy : y ∈ range j), j (k ⟨y, hy⟩) = y := fun y hy =>
    congrArg Subtype.val (hj.isEmbedding.toHomeomorph.apply_symm_apply ⟨y, hy⟩)
  obtain ⟨GZ, hGZ0, hGZz⟩ := h.2 Y (f.comp ⟨j, hj.continuous⟩) H h0
  let G : X × I → Y := fun p => if hp : p.1 ∈ range j then GZ (k ⟨p.1, hp⟩, p.2) else f p.1
  have hGj : G ∘ Prod.map j id = GZ := by
    funext q
    simp only [Function.comp, Prod.map, G, dite_eq_left (mem_range_self q.1), hk]
    rfl
  have hGc : G ∘ Prod.map (Subtype.val : ((range j)ᶜ : Set X) → X) id = fun q => f q.1.1 := by
    funext q
    simp only [Function.comp, Prod.map, G, dite_eq_right q.1.2]
  have hcont : Continuous G := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.1 ∈ range j
    · obtain ⟨y, hy⟩ := hp
      have hJ : IsOpenEmbedding (Prod.map j (id : I → I)) := hj.prodMap IsOpenEmbedding.id
      have : p = Prod.map j id (y, p.2) := by rw [Prod.map, hy]; rfl
      rw [this, ← hJ.continuousAt_iff, hGj]
      exact GZ.continuous.continuousAt
    · have hJ : IsOpenEmbedding (Prod.map (Subtype.val : ((range j)ᶜ : Set X) → X) (id : I → I)) :=
        hc.isOpen_compl.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
      have : p = Prod.map (Subtype.val : ((range j)ᶜ : Set X) → X) id (⟨p.1, hp⟩, p.2) := rfl
      rw [this, ← hJ.continuousAt_iff, hGc]
      exact (f.continuous.comp (continuous_subtype_val.comp continuous_fst)).continuousAt
  refine ⟨⟨G, hcont⟩, fun y => ?_, fun t => ?_⟩
  · show G (y, 0) = f y
    by_cases hy : y ∈ range j
    · simp only [G, dite_eq_left hy, hGZ0, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hjk]
    · simp only [G, dite_eq_right hy]
  · show G (j z, t) = H t
    simp only [G, dite_eq_left (mem_range_self z), hk, hGZz]

end PointHEP

/-- `x` lies in a clopen piece of `X` homeomorphic to an open subset of a real normed space: there
are an open embedding `j : Z → X` with closed range through `x` and an open embedding of `Z` into a
real normed space. -/
def EuclidPiece (X : Type) [TopologicalSpace X] (x : X) : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z) (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
    (j : Z → X) (e : Z → V), IsOpenEmbedding j ∧ IsClosed (range j) ∧ x ∈ range j ∧ IsOpenEmbedding e

namespace EuclidPiece

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

/-- Points of Euclidean pieces are closed cofibrations. -/
theorem pointHEP {x : X} (h : EuclidPiece X x) : PointHEP.{w} X x := by
  obtain ⟨Z, _, V, _, _, j, e, hj, hc, ⟨z, rfl⟩, he⟩ := h
  exact PointHEP.of_clopen j hj hc (PointHEP.of_isOpenEmbedding he z)

lemma of_isOpenEmbedding {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : X → V}
    (he : IsOpenEmbedding e) (x : X) : EuclidPiece X x :=
  ⟨X, inferInstance, V, inferInstance, inferInstance, id, e, IsOpenEmbedding.id, by simp, mem_range_self x, he⟩

lemma homeomorph (φ : X ≃ₜ X') {x : X} (h : EuclidPiece X x) : EuclidPiece X' (φ x) := by
  obtain ⟨Z, _, V, _, _, j, e, hj, hc, ⟨z, rfl⟩, he⟩ := h
  refine ⟨Z, inferInstance, V, inferInstance, inferInstance, φ ∘ j, e, φ.isOpenEmbedding.comp hj, ?_,
    mem_range_self z, he⟩
  rw [range_comp]; exact φ.isClosedMap _ hc

lemma sigma {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)] {i : ι} {x : X i}
    (h : EuclidPiece (X i) x) : EuclidPiece (Σ i, X i) ⟨i, x⟩ := by
  obtain ⟨Z, _, V, _, _, j, e, hj, hc, ⟨z, rfl⟩, he⟩ := h
  refine ⟨Z, inferInstance, V, inferInstance, inferInstance, Sigma.mk i ∘ j, e,
    IsOpenEmbedding.sigmaMk.comp hj, ?_, mem_range_self z, he⟩
  rw [range_comp]; exact isClosedMap_sigmaMk _ hc

lemma prod {x : X} {x' : X'} (h : EuclidPiece X x) (h' : EuclidPiece X' x') : EuclidPiece (X × X') (x, x') := by
  obtain ⟨Z, _, V, _, _, j, e, hj, hc, ⟨z, rfl⟩, he⟩ := h
  obtain ⟨Z', _, V', _, _, j', e', hj', hc', ⟨z', rfl⟩, he'⟩ := h'
  refine ⟨Z × Z', inferInstance, V × V', inferInstance, inferInstance, Prod.map j j', Prod.map e e',
    hj.prodMap hj', ?_, ⟨(z, z'), rfl⟩, he.prodMap he'⟩
  rw [range_prodMap]; exact hc.prod hc'

lemma pi {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, TopologicalSpace (X i)] {x : ∀ i, X i}
    (h : ∀ i, EuclidPiece (X i) (x i)) : EuclidPiece (∀ i, X i) x := by
  choose Z _ V _ _ j e hj hc hx he using h
  choose z hz using hx
  refine ⟨∀ i, Z i, inferInstance, ∀ i, V i, inferInstance, inferInstance, Pi.map j, Pi.map e,
    IsOpenEmbedding.piMap hj, ?_, ⟨z, funext hz⟩, IsOpenEmbedding.piMap he⟩
  rw [range_piMap]; exact isClosed_set_pi fun i _ => hc i

end EuclidPiece

end StableAdams.AlgebraicPermutativeCategories
