module

public import StableAdams.Geometry.RealAlgebraic.Triangulation.BarycentricSubdivision
import Mathlib.Analysis.Convex.Contractible
import Mathlib.CategoryTheory.Category.Init
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open Set Finset Topology
open StableAdams.ConnectiveComplexKTheory.SingularLocal

namespace StableAdams.AnalyticFiniteHomology

namespace Polyhedron

variable (L : OSC)

def multiStar (σ : Finset L.V) : Set (L.V → ℝ) :=
  {t | t ∈ L.real ∧ ∀ v ∈ σ, 0 < t v}

lemma starConvex_multiStar (σ : Finset L.V) (hne : σ.Nonempty) :
    StarConvex ℝ (L.bary σ) ((multiStar L) σ) := by
  intro t ht a b ha hb hab
  let q := a • L.bary σ + b • t
  have hq (v : L.V) : q v = a * L.bary σ v + b * t v := by simp [q]
  have hs : ∑ v, q v = 1 := by
    simp only [hq, Finset.sum_add_distrib, ← Finset.mul_sum, L.sum_bary hne, ht.1.2.1]
    linarith
  refine ⟨⟨fun v ↦ ?_, hs, ?_⟩, fun v hv ↦ ?_⟩
  · change 0 ≤ q v
    rw [hq]
    exact add_nonneg (mul_nonneg ha (L.bary_nonneg σ v)) (mul_nonneg hb (ht.1.1 v))
  · apply L.down _ ht.1.2.2 _ _ (L.supp_nonempty hs)
    intro v hv
    rw [L.mem_supp] at hv ⊢
    intro hzero
    apply hv
    have hnot : v ∉ σ := fun h ↦ (ht.2 v h).ne' hzero
    simp [hq, OSC.bary, hnot, hzero]
  · change 0 < q v
    rw [hq]
    have h1 := L.bary_pos hv
    have h2 := ht.2 v hv
    rcases lt_or_eq_of_le ha with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' h1) (mul_nonneg hb h2.le)
    · have hb' : b = 1 := by linarith
      simp [← ha', hb', h2]

lemma contractible_multiStar {σ : Finset L.V} (hne : σ.Nonempty)
    (h : ((multiStar L) σ).Nonempty) : ContractibleSpace ((multiStar L) σ) :=
  ((starConvex_multiStar L) σ hne).contractibleSpace h

def openStar (v : L.V) : Set L.real := {t | 0 < t.1 v}

lemma isOpen_openStar (v : L.V) : IsOpen ((openStar L) v) :=
  isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)

def multiStarHomeomorph (σ : Finset L.V) :
    (⋂ v ∈ σ, (openStar L) v) ≃ₜ (multiStar L) σ where
  toFun t := ⟨t.1.1, t.1.2, fun v hv ↦ (mem_iInter.mp (mem_iInter.mp t.2 v) hv)⟩
  invFun t := ⟨⟨t.1, t.2.1⟩, mem_iInter.mpr fun v ↦ mem_iInter.mpr fun hv ↦ t.2.2 v hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Polyhedron

open Polyhedron

end StableAdams.AnalyticFiniteHomology
