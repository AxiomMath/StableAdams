module

public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# The prism map `Δⁿ × I → Δⁿ⁺¹`

`prismMap n (z, s) = (s z₀, (1 - s) z₀, z₁, …, zₙ)` interpolates between the zeroth face
(`s = 0`) and the first face (`s = 1`) of `Δⁿ⁺¹`; it is a continuous surjection, hence a quotient
map, whose only nontrivial fibres lie over points with `z₀ = 0`. It converts simplicial relations
of singular simplices into homotopies relative to the boundary and back.
-/

open Set Topology

namespace StableAdams.GammaSpaceHomotopyTheory

namespace SingularCube

variable (n : ℕ)

/-- The prism map. -/
noncomputable def prismMap (p : stdSimplex ℝ (Fin (n + 1)) × unitInterval) :
    stdSimplex ℝ (Fin (n + 2)) :=
  ⟨Fin.cons ((p.2 : ℝ) * p.1.1 0) (Fin.cons ((1 - (p.2 : ℝ)) * p.1.1 0)
      (fun i : Fin n => p.1.1 i.succ)), by
    refine ⟨fun k => ?_, ?_⟩
    · refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
      · exact mul_nonneg p.2.2.1 (p.1.2.1 0)
      · exact mul_nonneg (sub_nonneg.2 p.2.2.2) (p.1.2.1 0)
      · exact p.1.2.1 _
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h := p.1.2.2
      rw [Fin.sum_univ_succ] at h
      linarith⟩

lemma continuous_prismMap : Continuous (prismMap n) := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
  · simp only [Fin.cons_zero]
    exact (continuous_subtype_val.comp continuous_snd).mul
      ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst))
  · simp only [Fin.cons_succ, Fin.cons_zero]
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst))
  · simp only [Fin.cons_succ]
    exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)

lemma prismMap_val (p : stdSimplex ℝ (Fin (n + 1)) × unitInterval) :
    (prismMap n p).1 = Fin.cons ((p.2 : ℝ) * p.1.1 0) (Fin.cons ((1 - (p.2 : ℝ)) * p.1.1 0)
      (fun i : Fin n => p.1.1 i.succ)) := rfl

/-- The prism map is surjective. -/
lemma prismMap_surjective : Function.Surjective (prismMap n) := by
  intro w
  set a := w.1 0
  set b := w.1 1
  let z : stdSimplex ℝ (Fin (n + 1)) := ⟨Fin.cons (a + b) (fun i : Fin n => w.1 i.succ.succ), by
    constructor
    · intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · simp only [Fin.cons_zero]; exact add_nonneg (w.2.1 0) (w.2.1 1)
      · simp only [Fin.cons_succ]; exact w.2.1 _
    · have h := w.2.2
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      change w.1 0 + (w.1 1 + _) = 1 at h
      change w.1 0 + w.1 1 + _ = 1
      linarith⟩
  by_cases hab : a + b = 0
  · have ha : a = 0 := le_antisymm (by linarith [w.2.1 1]) (w.2.1 0)
    have hb : b = 0 := by linarith
    refine ⟨(z, 0), Subtype.ext (funext fun k => ?_)⟩
    rw [prismMap_val]
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
    · simp only [Fin.cons_zero]
      change (0 : ℝ) * (a + b) = w.1 0
      rw [zero_mul]; exact ha.symm
    · simp only [Fin.cons_succ, Fin.cons_zero]
      change (1 - 0) * (a + b) = w.1 1
      rw [hab, mul_zero]; exact hb.symm
    · rfl
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg (w.2.1 0) (w.2.1 1)) (Ne.symm hab)
    let s : unitInterval := ⟨a / (a + b), div_nonneg (w.2.1 0) hpos.le,
      (div_le_one hpos).2 (by linarith [w.2.1 1])⟩
    refine ⟨(z, s), Subtype.ext (funext fun k => ?_)⟩
    rw [prismMap_val]
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
    · simp only [Fin.cons_zero]
      change a / (a + b) * (a + b) = a
      field_simp
    · simp only [Fin.cons_succ, Fin.cons_zero]
      change (1 - a / (a + b)) * (a + b) = w.1 (Fin.succ 0)
      field_simp
      ring_nf
      rfl
    · rfl

variable {n}

lemma map_succAbove_apply_succAbove (m : Fin (n + 2)) (v : stdSimplex ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) : (stdSimplex.map (Fin.succAbove m) v).1 (m.succAbove i) = v.1 i := by
  have := congrFun (stdSimplex.map_coe (S := ℝ) (Fin.succAbove m) v) (m.succAbove i)
  rw [FunOnFinite.linearMap_apply_apply] at this
  change (stdSimplex.map (Fin.succAbove m) v : Fin (n + 2) → ℝ) _ = _
  rw [this]
  have hs : ({x | m.succAbove x = m.succAbove i} : Finset (Fin (n + 1))) = {i} := by
    ext x; simp [Fin.succAbove_right_inj]
  rw [hs, Finset.sum_singleton]
  rfl

lemma map_succAbove_apply_self (m : Fin (n + 2)) (v : stdSimplex ℝ (Fin (n + 1))) :
    (stdSimplex.map (Fin.succAbove m) v).1 m = 0 := by
  have := congrFun (stdSimplex.map_coe (S := ℝ) (Fin.succAbove m) v) m
  rw [FunOnFinite.linearMap_apply_apply] at this
  change (stdSimplex.map (Fin.succAbove m) v : Fin (n + 2) → ℝ) _ = _
  rw [this]
  apply Finset.sum_eq_zero
  intro x hx
  simp [Fin.succAbove_ne] at hx

/-- Points with a vanishing coordinate lie on the corresponding face. -/
lemma exists_face_preimage (m : Fin (n + 2)) (w : stdSimplex ℝ (Fin (n + 2))) (hw : w.1 m = 0) :
    ∃ v : stdSimplex ℝ (Fin (n + 1)), stdSimplex.map (Fin.succAbove m) v = w := by
  refine ⟨⟨fun i => w.1 (m.succAbove i), fun i => w.2.1 _, ?_⟩, Subtype.ext (funext fun k => ?_)⟩
  · have h := w.2.2
    rw [Fin.sum_univ_succAbove _ m, hw, zero_add] at h
    exact h
  · rcases Fin.eq_self_or_eq_succAbove m k with rfl | ⟨i, rfl⟩
    · rw [map_succAbove_apply_self, hw]
    · rw [map_succAbove_apply_succAbove]

lemma prismMap_zero (z : stdSimplex ℝ (Fin (n + 1))) :
    prismMap n (z, 0) = stdSimplex.map (Fin.succAbove 0) z := by
  apply Subtype.ext
  funext k
  rw [prismMap_val]
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [map_succAbove_apply_self]; simp
  · rw [Fin.cons_succ, show (k.succ : Fin (n + 2)) = (0 : Fin (n + 2)).succAbove k from
      (Fin.succAbove_zero_apply k).symm, map_succAbove_apply_succAbove]
    refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · rfl

lemma prismMap_one (z : stdSimplex ℝ (Fin (n + 1))) :
    prismMap n (z, 1) = stdSimplex.map (Fin.succAbove 1) z := by
  apply Subtype.ext
  funext k
  rw [prismMap_val]
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [Fin.cons_zero, show (0 : Fin (n + 2)) = (1 : Fin (n + 2)).succAbove 0 from rfl,
      map_succAbove_apply_succAbove]
    simp
  · refine Fin.cases ?_ (fun k => ?_) k
    · change _ = (stdSimplex.map (Fin.succAbove 1) z).1 1
      rw [map_succAbove_apply_self]; simp
    · rw [Fin.cons_succ, Fin.cons_succ,
        show (k.succ.succ : Fin (n + 2)) = (1 : Fin (n + 2)).succAbove k.succ from ?_,
        map_succAbove_apply_succAbove]
      ext; simp [Fin.succAbove, Fin.lt_def]

/-- The fibres of the prism map. -/
lemma prismMap_inj {p q : stdSimplex ℝ (Fin (n + 1)) × unitInterval}
    (h : prismMap n p = prismMap n q) : p.1 = q.1 ∧ (p.2 = q.2 ∨ p.1.1 0 = 0) := by
  have hv := congrArg Subtype.val h
  rw [prismMap_val, prismMap_val] at hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp only [Fin.cons_zero] at h0
  change (1 - (p.2 : ℝ)) * p.1.1 0 = (1 - (q.2 : ℝ)) * q.1.1 0 at h1
  have hz0 : p.1.1 0 = q.1.1 0 := by linarith
  have hz : p.1 = q.1 := by
    apply Subtype.ext
    funext k
    refine Fin.cases hz0 (fun k => ?_) k
    have := congrFun hv k.succ.succ
    simpa using this
  refine ⟨hz, ?_⟩
  by_cases hp : p.1.1 0 = 0
  · exact Or.inr hp
  · left
    rw [← hz0] at h0
    exact Subtype.ext (mul_right_cancel₀ hp h0)

end SingularCube

end StableAdams.GammaSpaceHomotopyTheory
