module

public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology
open scoped BigOperators

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.SlicedFibre

attribute [local instance] Classical.propDecidable

variable {I : Type u} {J : Type v} [Fintype I] [Fintype J]
  (f : I → J) (b : stdSimplex ℝ J)

abbrev Slice := {w : stdSimplex ℝ I // stdSimplex.map f w = b}

abbrev Factors := (j : J) → stdSimplex ℝ {i : I // f i = j}

theorem sum_fibre (w : Slice f b) (j : J) :
    ∑ i : {i : I // f i = j}, w.1 i = b j := by
  classical
  have h := congrArg (fun z : stdSimplex ℝ J ↦ z j) w.2
  change FunOnFinite.linearMap ℝ ℝ f w.1 j = b j at h
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_subtype _ (p := fun i ↦ f i = j) (by simp)] at h
  exact h

def normalize (hb : ∀ j, 0 < b j) (w : Slice f b) : Factors f := fun j ↦
  ⟨fun i ↦ w.1 i / b j, fun i ↦ div_nonneg (stdSimplex.zero_le w.1 i) (hb j).le, by
    rw [← Finset.sum_div, sum_fibre, div_self (ne_of_gt (hb j))]⟩

def assemble (z : Factors f) : stdSimplex ℝ I :=
  ⟨fun i ↦ b (f i) * z (f i) ⟨i, rfl⟩,
    fun i ↦ mul_nonneg (stdSimplex.zero_le b _) (stdSimplex.zero_le (z _) _), by
      classical
      calc
        ∑ i, b (f i) * z (f i) ⟨i, rfl⟩ =
            ∑ j, ∑ i : {i : I // f i = j}, b (f i.1) * z (f i.1) ⟨i.1, rfl⟩ := by
              exact (Fintype.sum_fiberwise f (fun i ↦ b (f i) * z (f i) ⟨i, rfl⟩)).symm
        _ = ∑ j, b j := by
          apply Finset.sum_congr rfl
          intro j _
          have h : ∀ i : {i : I // f i = j},
              b (f i.1) * z (f i.1) ⟨i.1, rfl⟩ = b j * z j i := by
            intro i
            obtain ⟨i, hi⟩ := i
            subst j
            rfl
          simp_rw [h]
          rw [← Finset.mul_sum, stdSimplex.sum_eq_one (z j), mul_one]
        _ = 1 := stdSimplex.sum_eq_one b⟩

theorem map_assemble (z : Factors f) : stdSimplex.map f (assemble f b z) = b := by
  classical
  ext j
  change FunOnFinite.linearMap ℝ ℝ f (assemble f b z) j = b j
  rw [FunOnFinite.linearMap_apply_apply]
  change (∑ i with f i = j, b (f i) * z (f i) ⟨i, rfl⟩) = b j
  rw [Finset.sum_subtype _ (p := fun i ↦ f i = j) (by simp)]
  have h : ∀ i : {i : I // f i = j},
      b (f i.1) * z (f i.1) ⟨i.1, rfl⟩ = b j * z j i := by
    intro i
    obtain ⟨i, hi⟩ := i
    subst j
    rfl
  simp_rw [h]
  rw [← Finset.mul_sum, stdSimplex.sum_eq_one (z j), mul_one]

def denormalize (z : Factors f) : Slice f b := ⟨assemble f b z, map_assemble f b z⟩

theorem denormalize_normalize (hb : ∀ j, 0 < b j) (w : Slice f b) :
    denormalize f b (normalize f b hb w) = w := by
  apply Subtype.ext
  ext i
  exact mul_div_cancel₀ _ (ne_of_gt (hb (f i)))

theorem normalize_denormalize (hb : ∀ j, 0 < b j) (z : Factors f) :
    normalize f b hb (denormalize f b z) = z := by
  funext j
  ext i
  change (b (f i.1) * z (f i.1) ⟨i.1, rfl⟩) / b j = z j i
  obtain ⟨i, hi⟩ := i
  subst j
  exact mul_div_cancel_left₀ _ (ne_of_gt (hb (f i)))

theorem continuous_normalize (hb : ∀ j, 0 < b j) :
    Continuous (normalize f b hb) := by
  refine continuous_pi fun j ↦ Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  exact ((continuous_apply i.1).comp (continuous_subtype_val.comp continuous_subtype_val)).div_const _

theorem continuous_denormalize : Continuous (denormalize f b) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _) _
  exact continuous_const.mul ((continuous_apply (⟨i, rfl⟩ : {i' : I // f i' = f i})).comp
    (continuous_subtype_val.comp (continuous_apply (f i))))

def sliceHomeo (hb : ∀ j, 0 < b j) : Slice f b ≃ₜ Factors f where
  toFun := normalize f b hb
  invFun := denormalize f b
  left_inv := denormalize_normalize f b hb
  right_inv := normalize_denormalize f b hb
  continuous_toFun := continuous_normalize f b hb
  continuous_invFun := continuous_denormalize f b

theorem sliceHomeo_apply (hb : ∀ j, 0 < b j) (w : Slice f b)
    (j : J) (i : {i : I // f i = j}) :
    sliceHomeo f b hb w j i = w.1 i / b j := rfl

theorem sliceHomeo_symm_apply (hb : ∀ j, 0 < b j) (z : Factors f) (i : I) :
    ((sliceHomeo f b hb).symm z).1 i = b (f i) * z (f i) ⟨i, rfl⟩ := rfl

theorem sliceHomeo_coordinate_pos (hb : ∀ j, 0 < b j) (w : Slice f b)
    (j : J) (i : {i : I // f i = j}) :
    0 < sliceHomeo f b hb w j i ↔ 0 < w.1 i := by
  exact div_pos_iff_of_pos_right (hb j)

end StableAdams.ArithmeticFractureSquare.SlicedFibre
