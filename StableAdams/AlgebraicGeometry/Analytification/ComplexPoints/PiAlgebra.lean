module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.UnibranchDense
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points of a finite product

For a finite family `B i` of `ℂ`-algebras:

* `piIncl i : AffPt (B i) → AffPt (Π i, B i)`, `χ ↦ χ ∘ evalᵢ`; **`isOpenEmbedding_piIncl`**: an open embedding
  onto the clopen piece `{x | x eᵢ ≠ 0}`, `eᵢ = Pi.single i 1`;
* **`exists_piIncl`**: every point of the product comes from exactly such a piece;
* **`unibranchDense_pi`**: `UnibranchDense` passes to finite products.
-/

noncomputable section

open Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Type) [∀ i, CommRing (B i)] [∀ i, Algebra ℂ (B i)]

/-- The inclusion of the points of a factor. -/
def piIncl (i : ι) : AffPt (B i) → AffPt (∀ i, B i) := comap (Pi.evalAlgHom ℂ B i)

omit [Fintype ι] [DecidableEq ι] in
lemma piIncl_apply (i : ι) (y : AffPt (B i)) (b : ∀ i, B i) : piIncl B i y b = y (b i) := rfl

omit [Fintype ι] in
lemma isInducing_piIncl (i : ι) : IsInducing (piIncl B i) := by
  let E : AffPt (∀ i, B i) → B i → ℂ := fun x b' => x (Pi.single i b')
  have hE : Continuous E := continuous_pi fun b' => AffPt.continuous_apply _
  have hcomp : E ∘ piIncl B i = AffPt.eval := by
    funext y b'
    show y ((Pi.single i b' : ∀ j, B j) i) = y b'
    rw [Pi.single_eq_same]
  refine IsInducing.of_comp (continuous_comap _) hE ?_
  rw [hcomp]
  exact isEmbedding_eval.isInducing

omit [Fintype ι] in
lemma piIncl_injective (i : ι) : Function.Injective (piIncl B i) := fun y y' h =>
  AlgHom.ext fun b' => by
    have := congrArg (fun x : AffPt (∀ i, B i) => x (Pi.single i b')) h
    simpa [piIncl_apply] using this

lemma piIncl_single (i : ι) (y : AffPt (B i)) : piIncl B i y (Pi.single i 1) = 1 := by
  rw [piIncl_apply, Pi.single_eq_same, map_one]

omit [Fintype ι] in
lemma point_idem (x : AffPt (∀ i, B i)) (i : ι) : x (Pi.single i 1) = 0 ∨ x (Pi.single i 1) = 1 := by
  have h : x (Pi.single i 1) * x (Pi.single i 1) = x (Pi.single i 1) := by
    rw [← map_mul, ← Pi.single_mul, mul_one]
  have h2 : x (Pi.single i 1) * (x (Pi.single i 1) - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.1 h2 with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.1 h1)

/-- The factor point of a point in the `i`-th piece. -/
def piRestr (x : AffPt (∀ i, B i)) (i : ι) (hx : x (Pi.single i 1) = 1) : AffPt (B i) where
  toFun b := x (Pi.single i b)
  map_one' := hx
  map_mul' a b := by rw [Pi.single_mul, map_mul]
  map_zero' := by rw [Pi.single_zero, map_zero]
  map_add' a b := by rw [Pi.single_add, map_add]
  commutes' c := by
    have : (Pi.single i (algebraMap ℂ (B i) c) : ∀ j, B j) = algebraMap ℂ (∀ j, B j) c * Pi.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    show x (Pi.single i (algebraMap ℂ (B i) c)) = algebraMap ℂ ℂ c
    rw [this, map_mul, hx, mul_one, AlgHom.commutes]

omit [Fintype ι] in
lemma piIncl_piRestr (x : AffPt (∀ i, B i)) (i : ι) (hx : x (Pi.single i 1) = 1) :
    piIncl B i (piRestr B x i hx) = x := by
  refine AlgHom.ext fun b => ?_
  show x (Pi.single i (b i)) = x b
  have h0 : (b - Pi.single i (b i)) * Pi.single i 1 = 0 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have h1 : x (b - Pi.single i (b i)) = 0 := by
    have := congrArg x h0
    rw [map_mul, hx, mul_one, map_zero] at this
    exact this
  rw [map_sub, sub_eq_zero] at h1
  exact h1.symm

/-- **Every point of a finite product lies in exactly one factor piece.** -/
theorem exists_piIncl (x : AffPt (∀ i, B i)) : ∃ i, ∃ y : AffPt (B i), piIncl B i y = x := by
  have hsum : (∑ i, (Pi.single i 1 : ∀ j, B j)) = 1 := by
    ext j
    simp [Finset.sum_apply]
  have h1 : ∑ i, x (Pi.single i 1) = 1 := by rw [← map_sum, hsum, map_one]
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero : ∑ i, x (Pi.single i 1) ≠ 0)
  have hx : x (Pi.single i 1) = 1 := (point_idem B x i).resolve_left hi
  exact ⟨i, piRestr B x i hx, piIncl_piRestr B x i hx⟩

/-- **The factor pieces are open embeddings.** -/
theorem isOpenEmbedding_piIncl (i : ι) : IsOpenEmbedding (piIncl B i) := by
  refine ⟨⟨isInducing_piIncl B i, piIncl_injective B i⟩, ?_⟩
  have hrange : Set.range (piIncl B i) = {x | x (Pi.single i 1) ≠ 0} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩; rw [Set.mem_ofPred_eq, piIncl_single]; exact one_ne_zero
    · intro hx
      have hx1 : x (Pi.single i 1) = 1 := (point_idem B x i).resolve_left hx
      exact ⟨piRestr B x i hx1, piIncl_piRestr B x i hx1⟩
  rw [hrange]
  exact isOpen_ne_fun (AffPt.continuous_apply _) continuous_const

/-- **Unibranch density passes to finite products.** -/
theorem unibranchDense_pi (hB : ∀ i, UnibranchDense (B i)) : UnibranchDense (∀ i, B i) := by
  intro h hh
  have hhi : ∀ i, h i ∈ nonZeroDivisors (B i) := fun i => by
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have : h * (Pi.single i a : ∀ j, B j) = 0 := by
        ext j; by_cases hj : j = i
        · subst hj; simpa using ha
        · simp [hj]
      have h2 := (mem_nonZeroDivisors_iff.1 hh).1 _ this
      simpa using congrFun h2 i
    · have : (Pi.single i a : ∀ j, B j) * h = 0 := by
        ext j; by_cases hj : j = i
        · subst hj; simpa using ha
        · simp [hj]
      have h2 := (mem_nonZeroDivisors_iff.1 hh).2 _ this
      simpa using congrFun h2 i
  refine ⟨?_, fun x hx U hU => ?_⟩
  · rw [dense_iff_inter_open]
    intro N hN ⟨x, hxN⟩
    obtain ⟨i, y, rfl⟩ := exists_piIncl B x
    have hN' : IsOpen (piIncl B i ⁻¹' N) := hN.preimage (continuous_comap _)
    obtain ⟨y', hy'N, hy'h⟩ := dense_iff_inter_open.1 ((hB i) (h i) (hhi i)).1 _ hN' ⟨y, hxN⟩
    exact ⟨piIncl B i y', hy'N, hy'h⟩
  · obtain ⟨i, y, rfl⟩ := exists_piIncl B x
    have hy : y (h i) = 0 := hx
    have hU' : piIncl B i ⁻¹' U ∈ 𝓝 y := (continuous_comap _).continuousAt.preimage_mem_nhds hU
    obtain ⟨V, hV, hVU, hVc⟩ := ((hB i) (h i) (hhi i)).2 y hy _ hU'
    refine ⟨piIncl B i '' V, (isOpenEmbedding_piIncl B i).isOpenMap.image_mem_nhds hV,
      fun z ⟨w, hw, hwz⟩ => hwz ▸ hVU hw, ?_⟩
    have himg : piIncl B i '' V ∩ {z | z h ≠ 0} = piIncl B i '' (V ∩ {w | w (h i) ≠ 0}) := by
      ext z
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hz⟩; exact ⟨w, ⟨hw, hz⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hwh⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, hwh⟩
    rw [himg]
    exact hVc.image _ (continuous_comap _).continuousOn

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
