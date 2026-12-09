module

public import StableAdams.AlgebraicGeometry.Analytification.FiniteHomology.RadialPolynomial
public import StableAdams.AlgebraicGeometry.Analytification.FiniteHomology.RadialMap
public import StableAdams.Geometry.RealAlgebraic.LocalContractibility.Realification
public import StableAdams.AlgebraicTopology.SingularHomology.Finiteness.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.MvPolynomial
import StableAdams.AlgebraicTopology.SingularHomology.Finiteness.TriangulatedDifference
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Set Topology Metric MvPolynomial
open StableAdams.ConnectiveComplexKTheory.SingularLocal

namespace StableAdams.AnalyticFiniteHomology

def radialCompactSet {n : ℕ} (T : Finset (MvPolynomial (Fin n) ℝ)) :
    Set (Fin (n + 1) → ℝ) :=
  {z | (∀ P ∈ T, eval z (radialPolynomial P) = 0) ∧
    0 ≤ z 0 ∧ ∑ i, z i ^ 2 = 1}

def radialBoundary (n : ℕ) : Set (Fin (n + 1) → ℝ) := {z | z 0 = 0}

lemma finiteHomology_radialDifference (k : Type) [Field k] [Finite k] {n : ℕ}
    (T : Finset (MvPolynomial (Fin n) ℝ)) :
    HasFiniteHomology k (TopCat.of ↥(radialCompactSet T \ radialBoundary n)) := by
  classical
  let q : MvPolynomial (Fin (n + 1)) ℝ := 1 - ∑ i, X i ^ 2
  let F := T.image radialPolynomial ∪ {q, X 0}
  have hevq : ∀ z, eval z q = 1 - ∑ i, z i ^ 2 := by intro z; simp [q]
  obtain ⟨𝒞, hcad, _, hcov, _, hsign⟩ := exists_cad (n + 1) F
  have hKcl : IsClosed (radialCompactSet T) := by
    have heq : radialCompactSet T =
        (⋂ P ∈ T, {z | eval z (radialPolynomial P) = 0}) ∩
          ({z | 0 ≤ z 0} ∩ {z | ∑ i, z i ^ 2 = 1}) := by
      ext z
      simp [radialCompactSet]
    rw [heq]
    refine (isClosed_biInter fun P _ ↦
      isClosed_eq (MvPolynomial.continuous_eval _) continuous_const).inter ?_
    exact (isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hKbd : Bornology.IsBounded (radialCompactSet T) := by
    refine (isBounded_closedBall (x := (0 : Fin (n + 1) → ℝ)) (r := 1)).subset ?_
    intro z hz
    rw [mem_closedBall, dist_pi_le_iff zero_le_one]
    intro i
    have hi : z i ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun j ↦ z j ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [hz.2.2] at this
      exact this
    rw [Real.dist_eq]
    simp only [Pi.zero_apply, sub_zero]
    nlinarith [abs_nonneg (z i), sq_abs (z i)]
  have hKc := Metric.isCompact_of_isClosed_isBounded hKcl hKbd
  have hKcells : ∀ C ∈ 𝒞, (C ∩ radialCompactSet T).Nonempty →
      C ⊆ radialCompactSet T := by
    rintro C hC ⟨z, hzC, hzK⟩ y hy
    refine ⟨fun P hP ↦ ?_, ?_, ?_⟩
    · have hsignP := hsign C hC (radialPolynomial P)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP)) y hy z hzC
      rw [hzK.1 P hP, sign_zero] at hsignP
      exact sign_eq_zero_iff.1 hsignP
    · have hs := hsign C hC (X 0) (by simp [F]) y hy z hzC
      simp only [eval_X] at hs
      rcases hzK.2.1.eq_or_lt with he | he
      · rw [← he, sign_zero] at hs
        exact (sign_eq_zero_iff.1 hs).ge
      · rw [sign_pos he] at hs
        exact (sign_eq_one_iff.1 hs).le
    · have hs := hsign C hC q (by simp [F]) y hy z hzC
      rw [hevq z, hzK.2.2, sub_self, sign_zero] at hs
      have he := sign_eq_zero_iff.1 hs
      rw [hevq y] at he
      linarith
  have hBc : ∀ C ∈ 𝒞, (C ∩ radialBoundary n).Nonempty → C ⊆ radialBoundary n := by
    rintro C hC ⟨z, hzC, hzB⟩ y hy
    have hs := hsign C hC (X 0) (by simp [F]) y hy z hzC
    simp only [eval_X] at hs
    rw [hzB, sign_zero] at hs
    exact sign_eq_zero_iff.1 hs
  exact finiteHomology_triangulatedDifference k 𝒞 (radialCompactSet T) (radialBoundary n)
    (triangulate (n + 1) 𝒞 hcad hcov _ hKc hKcells)
    (isClosed_eq (continuous_apply 0) continuous_const) hBc

lemma radialMap_mem_difference_iff {n : ℕ} (T : Finset (MvPolynomial (Fin n) ℝ))
    (x : Fin n → ℝ) :
    radialMap x ∈ radialCompactSet T \ radialBoundary n ↔
      x ∈ rZero (T : Set (MvPolynomial (Fin n) ℝ)) := by
  have hm := radialMap_mem x
  have hpol : ∀ P, eval (radialMap x) (radialPolynomial P) = 0 ↔ eval x P = 0 := by
    intro P
    rw [eval_radialPolynomial_eq_zero_iff P _ hm.1.ne']
    change eval (radialInverse (radialMap x)) P = 0 ↔ _
    rw [radialInverse_radialMap]
  constructor
  · intro hx P hP
    exact (hpol P).1 (hx.1.1 P hP)
  · intro hx
    exact ⟨⟨fun P hP ↦ (hpol P).2 (hx P hP), hm.1.le, hm.2⟩, hm.1.ne'⟩

def radialZeroHomeomorph {n : ℕ} (T : Finset (MvPolynomial (Fin n) ℝ)) :
    rZero (T : Set (MvPolynomial (Fin n) ℝ)) ≃ₜ
      ↥(radialCompactSet T \ radialBoundary n) where
  toFun x := ⟨radialMap x.val, (radialMap_mem_difference_iff T _).2 x.property⟩
  invFun z := ⟨radialInverse z.val, (radialMap_mem_difference_iff T _).1 (by
    have hz : z.val ∈ upperHemisphere n := ⟨lt_of_le_of_ne z.property.1.2.1
      (Ne.symm z.property.2), z.property.1.2.2⟩
    rw [radialMap_radialInverse hz]
    exact z.property)⟩
  left_inv x := Subtype.ext (radialInverse_radialMap x.val)
  right_inv z := Subtype.ext (radialMap_radialInverse
    ⟨lt_of_le_of_ne z.property.1.2.1 (Ne.symm z.property.2), z.property.1.2.2⟩)
  continuous_toFun := ((continuous_radialMap n).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i ↦
    ((continuous_apply i.succ).comp continuous_subtype_val).div
      ((continuous_apply 0).comp continuous_subtype_val) (fun z ↦ z.property.2)) _

theorem finiteHomology_rZero_finset (k : Type) [Field k] [Finite k] {n : ℕ}
    (T : Finset (MvPolynomial (Fin n) ℝ)) :
    HasFiniteHomology k (TopCat.of (rZero (T : Set (MvPolynomial (Fin n) ℝ)))) :=
  finiteHomology_of_homeomorph k (radialZeroHomeomorph T) (finiteHomology_radialDifference k T)

end StableAdams.AnalyticFiniteHomology
