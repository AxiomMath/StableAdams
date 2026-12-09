module

public import StableAdams.Geometry.Manifold.PontryaginThom.CapCollapse
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
Reusable coordinates for the northern and southern charts of a Euclidean unit sphere.
Adapted from the adjacent Pontryagin--Thom development.
-/

noncomputable section

open scoped Topology unitInterval ContDiff
open Metric Set Function Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

/-! ### Dropping and appending the last coordinate -/

/-- The linear map `ℝ^{m+1} → ℝ^m` forgetting the last coordinate. -/
def initLM (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun w := WithLp.toLp 2 (Fin.init (WithLp.ofLp w))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The continuous linear map `ℝ^{m+1} → ℝ^m` forgetting the last coordinate. -/
def initCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (initLM m).toContinuousLinearMap

@[simp] lemma initCLM_apply (m : ℕ) (w : EuclideanSpace ℝ (Fin (m + 1)))
    (j : Fin m) : initCLM m w j = w j.castSucc :=
  rfl

/-- The linear map `ℝ^m → ℝ^{m+1}` appending a last coordinate `0`. -/
def embedLM (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun y := WithLp.toLp 2 (Fin.snoc (WithLp.ofLp y) 0)
  map_add' y z := by
    apply (WithLp.equiv 2 _).injective
    funext i
    induction i using Fin.lastCases with
    | last => simp [Fin.snoc_last]
    | cast j => simp [Fin.snoc_castSucc]
  map_smul' c y := by
    apply (WithLp.equiv 2 _).injective
    funext i
    induction i using Fin.lastCases with
    | last => simp [Fin.snoc_last]
    | cast j => simp [Fin.snoc_castSucc]

/-- The continuous linear map `ℝ^m → ℝ^{m+1}` appending a last coordinate `0`. -/
def embedCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (embedLM m).toContinuousLinearMap

@[simp] lemma embedCLM_apply_castSucc (m : ℕ) (y : EuclideanSpace ℝ (Fin m))
    (j : Fin m) : embedCLM m y j.castSucc = y j := by
  show (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp y) 0) j.castSucc = y j
  exact Fin.snoc_castSucc _ _ j

@[simp] lemma embedCLM_apply_last (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    embedCLM m y (Fin.last m) = 0 := by
  show (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp y) 0) (Fin.last m) = 0
  exact Fin.snoc_last _ _

lemma initCLM_embedCLM (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    initCLM m (embedCLM m y) = y := by
  apply (WithLp.equiv 2 _).injective
  funext j
  simp

lemma initCLM_eLast (n : ℕ) : initCLM n (eLast n) = 0 := by
  apply (WithLp.equiv 2 _).injective
  funext j
  have hne : (j.castSucc : Fin (n + 1)) ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
  simp [eLast, hne]

/-- Every vector splits as its horizontal part plus its vertical part. -/
lemma eq_embed_init_add {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1))) :
    w = embedCLM n (initCLM n w) + vertC w • eLast n := by
  apply (WithLp.equiv 2 _).injective
  funext i
  induction i using Fin.lastCases with
  | last => simp [vertC, eLast]
  | cast j =>
    have hne : (j.castSucc : Fin (n + 1)) ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
    simp [eLast, hne]

lemma norm_sq_eq_sum {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

/-- Pythagoras for the horizontal/vertical splitting. -/
lemma norm_sq_split {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖w‖ ^ 2 = ‖initCLM n w‖ ^ 2 + vertC w ^ 2 := by
  rw [norm_sq_eq_sum, norm_sq_eq_sum, Fin.sum_univ_castSucc]
  simp [vertC]

/-! ### The two points of the sphere over a horizontal value -/

/-- The northern point of the unit sphere over `y ∈ ℝⁿ` (for `‖y‖ ≤ 1`). -/
def northPoint {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  embedCLM n y + Real.sqrt (1 - ‖y‖ ^ 2) • eLast n

/-- The southern point of the unit sphere over `y ∈ ℝⁿ` (for `‖y‖ ≤ 1`). -/
def southPointOf {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  embedCLM n y - Real.sqrt (1 - ‖y‖ ^ 2) • eLast n

lemma initCLM_northPoint {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    initCLM n (northPoint y) = y := by
  rw [northPoint, map_add, map_smul, initCLM_embedCLM, initCLM_eLast, smul_zero,
    add_zero]

lemma initCLM_southPointOf {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    initCLM n (southPointOf y) = y := by
  rw [southPointOf, map_sub, map_smul, initCLM_embedCLM, initCLM_eLast, smul_zero,
    sub_zero]

lemma vertC_northPoint {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    vertC (northPoint y) = Real.sqrt (1 - ‖y‖ ^ 2) := by
  show (northPoint y) (Fin.last n) = _
  rw [northPoint]
  simp [eLast]

lemma vertC_southPointOf {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    vertC (southPointOf y) = -Real.sqrt (1 - ‖y‖ ^ 2) := by
  show (southPointOf y) (Fin.last n) = _
  rw [southPointOf]
  simp [eLast]

/-- Dichotomy: a unit vector with horizontal part `y` is the northern or the
southern point over `y`. -/
lemma init_eq_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : ‖w‖ = 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    initCLM n w = y ↔ w = northPoint y ∨ w = southPointOf y := by
  constructor
  · intro h
    have hsplit : ‖w‖ ^ 2 = ‖initCLM n w‖ ^ 2 + vertC w ^ 2 := norm_sq_split w
    rw [hw, h] at hsplit
    have hsq : vertC w ^ 2 = 1 - ‖y‖ ^ 2 := by linarith [hsplit]
    have habs : |vertC w| = Real.sqrt (1 - ‖y‖ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, hsq]
    have hdecomp : w = embedCLM n (initCLM n w) + vertC w • eLast n :=
      eq_embed_init_add w
    rcases (abs_eq (Real.sqrt_nonneg _)).mp habs with hv | hv
    · left
      rw [northPoint, ← hv, ← h]
      exact hdecomp
    · right
      rw [southPointOf, sub_eq_add_neg, ← neg_smul, ← hv, ← h]
      exact hdecomp
  · rintro (rfl | rfl)
    · exact initCLM_northPoint y
    · exact initCLM_southPointOf y

lemma vertC_northPoint_pos {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ < 1) : 0 < vertC (northPoint y) := by
  rw [vertC_northPoint]
  apply Real.sqrt_pos.mpr
  have h0 : 0 ≤ ‖y‖ := norm_nonneg y
  nlinarith

lemma vertC_southPointOf_neg {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ < 1) : vertC (southPointOf y) < 0 := by
  rw [vertC_southPointOf, neg_lt, neg_zero]
  apply Real.sqrt_pos.mpr
  have h0 : 0 ≤ ‖y‖ := norm_nonneg y
  nlinarith

/-! ### Smooth normalization -/

/-- Normalizing a smooth nonvanishing map into an inner product space is smooth. -/
lemma contDiff_normalize_comp {X E' : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {f : X → E'} (hf : ContDiff ℝ ∞ f) (h0 : ∀ x, f x ≠ 0) :
    ContDiff ℝ ∞ fun x => ‖f x‖⁻¹ • f x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hnorm : ContDiffAt ℝ ∞ (fun x => ‖f x‖) x := hf.contDiffAt.norm ℝ (h0 x)
  exact (hnorm.inv (norm_ne_zero_iff.mpr (h0 x))).smul hf.contDiffAt

/-! ### The plateaued representative of an approximation -/


end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
