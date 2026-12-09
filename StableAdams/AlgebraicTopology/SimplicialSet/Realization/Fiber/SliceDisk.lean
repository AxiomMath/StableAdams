module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.SimplexSlice
public import StableAdams.Topology.Homotopy.Cube.BallSimplex
public import StableAdams.Topology.CWComplex.Classical.CGWHProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open Set Metric Topology
open scoped BigOperators

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.SlicedFibre

attribute [local instance] Classical.propDecidable

def simplexReindex {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    (e : A ≃ B) : stdSimplex ℝ A ≃ₜ stdSimplex ℝ B where
  toFun := stdSimplex.map e
  invFun := stdSimplex.map e.symm
  left_inv w := by
    rw [stdSimplex.map_comp_apply]
    simp
  right_inv w := by
    rw [stdSimplex.map_comp_apply]
    simp
  continuous_toFun := stdSimplex.continuous_map e
  continuous_invFun := stdSimplex.continuous_map e.symm

theorem simplexReindex_apply {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    (e : A ≃ B) (w : stdSimplex ℝ A) (b : B) :
    simplexReindex e w b = w (e.symm b) := by
  classical
  change FunOnFinite.linearMap ℝ ℝ e w b = _
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_single (e.symm b)
  · intro i hi hine
    exact False.elim (hine (e.injective ((Finset.mem_filter.1 hi).2.trans (e.apply_symm_apply b).symm)))
  · intro h
    exact False.elim (h (by simp))

variable {J : Type v} [Fintype J]

def disksPi (m : J → ℕ) :
    (Set.univ.pi (fun j ↦ closedBall (0 : Fin (m j) → ℝ) 1)) ≃ₜ
      ((j : J) → closedBall (0 : Fin (m j) → ℝ) 1) where
  toFun x j := ⟨x.1 j, x.2 j (Set.mem_univ _)⟩
  invFun z := ⟨fun j ↦ (z j).1, fun j _ ↦ (z j).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun j ↦ Continuous.subtype_mk
    ((continuous_apply j).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j)) _

def productDisks (m : J → ℕ) :
    closedBall (0 : Fin (∑ j, m j) → ℝ) 1 ≃ₜ
      ((j : J) → closedBall (0 : Fin (m j) → ℝ) 1) :=
  (((StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct.diskIso (n := ∑ j, m j) m rfl).toHomeomorph.image
    (closedBall 0 1)).trans
      (Homeomorph.setCongr (StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct.diskIso_image_closedBall m rfl))).trans
        (disksPi m)

theorem productDisks_ball_iff (m : J → ℕ)
    (x : closedBall (0 : Fin (∑ j, m j) → ℝ) 1) :
    (x.1 ∈ ball 0 1) ↔ ∀ j, (productDisks m x j).1 ∈ ball 0 1 := by
  rw [← StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct.diskIso_preimage_ball (n := ∑ j, m j) m rfl]
  change (∀ j, j ∈ (Set.univ : Set J) →
    StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct.diskIso (n := ∑ j, m j) m rfl x.1 j ∈ ball 0 1) ↔
      ∀ j, StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct.diskIso (n := ∑ j, m j) m rfl x.1 j ∈ ball 0 1
  simp only [Set.mem_univ, forall_const]

variable {I : Type u} [Fintype I] (f : I → J)

abbrev blockDim (j : J) := Fintype.card {i : I // f i = j} - 1

def blockEquiv (hf : Function.Surjective f) (j : J) :
    Fin (blockDim f j + 1) ≃ {i : I // f i = j} := by
  have hn : Nonempty {i : I // f i = j} := by
    obtain ⟨i, hi⟩ := hf j
    exact ⟨⟨i, hi⟩⟩
  exact (Fintype.equivFinOfCardEq (Nat.sub_add_cancel (Fintype.card_pos_iff.2 hn)).symm).symm

def blockDisk (hf : Function.Surjective f) (j : J) :
    closedBall (0 : Fin (blockDim f j) → ℝ) 1 ≃ₜ stdSimplex ℝ {i : I // f i = j} :=
  (StableAdams.GammaSpaceHomotopyTheory.RealizationCW.ballSimplex (blockDim f j)).trans (simplexReindex (blockEquiv f hf j))

omit [Fintype J] in
theorem blockDisk_pos_iff (hf : Function.Surjective f) (j : J)
    (x : closedBall (0 : Fin (blockDim f j) → ℝ) 1) :
    (∀ i, 0 < blockDisk f hf j x i) ↔ x.1 ∈ ball 0 1 := by
  have h : (∀ i, 0 < blockDisk f hf j x i) ↔
      ∀ k, 0 < StableAdams.GammaSpaceHomotopyTheory.RealizationCW.ballSimplex (blockDim f j) x k := by
    simp only [blockDisk, Homeomorph.trans_apply, simplexReindex_apply]
    constructor
    · intro h k
      obtain ⟨i, hi⟩ := (blockEquiv f hf j).symm.surjective k
      simpa only [hi] using h i
    · intro h i
      exact h _
  exact h.trans (StableAdams.GammaSpaceHomotopyTheory.RealizationCW.ballSimplex_pos_iff _ x)

def sliceDisk (hf : Function.Surjective f) (b : stdSimplex ℝ J)
    (hb : ∀ j, 0 < b j) :
    closedBall (0 : Fin (∑ j, blockDim f j) → ℝ) 1 ≃ₜ Slice f b :=
  ((productDisks (blockDim f)).trans (Homeomorph.piCongrRight (blockDisk f hf))).trans
    (sliceHomeo f b hb).symm

theorem sliceDisk_pos_iff (hf : Function.Surjective f) (b : stdSimplex ℝ J)
    (hb : ∀ j, 0 < b j) (x : closedBall (0 : Fin (∑ j, blockDim f j) → ℝ) 1) :
    (∀ i, 0 < (sliceDisk f hf b hb x).1 i) ↔ x.1 ∈ ball 0 1 := by
  rw [productDisks_ball_iff]
  have hn : ∀ j, normalize f b hb (sliceDisk f hf b hb x) j =
      blockDisk f hf j (productDisks (blockDim f) x j) := by
    intro j
    exact congrFun ((sliceHomeo f b hb).apply_symm_apply
      ((Homeomorph.piCongrRight (blockDisk f hf)) (productDisks (blockDim f) x))) j
  constructor
  · intro h j
    apply (blockDisk_pos_iff f hf j _).1
    intro i
    rw [← hn j]
    exact (sliceHomeo_coordinate_pos f b hb _ j i).2 (h i)
  · intro h i
    have hp := (blockDisk_pos_iff f hf (f i) _).2 (h (f i)) ⟨i, rfl⟩
    rw [← hn (f i)] at hp
    exact (sliceHomeo_coordinate_pos f b hb _ (f i) ⟨i, rfl⟩).1 hp

theorem sum_blockDim (hf : Function.Surjective f) :
    (∑ j, blockDim f j) = Fintype.card I - Fintype.card J := by
  have hn : ∀ j, 0 < Fintype.card {i : I // f i = j} := fun j ↦ by
    apply Fintype.card_pos_iff.2
    obtain ⟨i, hi⟩ := hf j
    exact ⟨⟨i, hi⟩⟩
  have hsum : (∑ j, blockDim f j) + Fintype.card J = Fintype.card I := by
    calc
      (∑ j, blockDim f j) + Fintype.card J =
          ∑ j, (blockDim f j + 1) := by simp [Finset.sum_add_distrib]
      _ = ∑ j, Fintype.card {i : I // f i = j} := by
        congr 1
        funext j
        exact Nat.sub_add_cancel (hn j)
      _ = Fintype.card I := by simpa using Fintype.sum_fiberwise f (fun _ ↦ 1 : I → ℕ)
  omega

end StableAdams.ArithmeticFractureSquare.SlicedFibre
