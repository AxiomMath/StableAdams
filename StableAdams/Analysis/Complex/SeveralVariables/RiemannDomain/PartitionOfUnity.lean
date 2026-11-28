module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Sheet
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.Cutoff
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TopologicalSupport

@[expose] public section

/-!
# Partitions of unity subordinate to sheets

For a compact `L ⊆ X`, there are finitely many sheets `sheet (xs i) (Ws i)` with chart cutoffs
`ρs i`, such that every point of `L` has a neighbourhood on which some lifted cutoff is `1`
(`exists_sheet_cover`). The functions `χ_i = lb(ρ_i) ∏_{l<i} (1 - lb(ρ_l))` are smooth, compactly
supported in the sheets, and sum to `1` near `L` (`sum_chi_eventually_one`).
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)} {q : X → Ω}
  (hΩ : IsOpen Ω) (hq : IsCoveringMap q)

/-- Data of a sheet with a chart cutoff. -/
structure SheetCut (hq : IsCoveringMap q) where
  /-- the base point -/
  x : X
  /-- the chart domain -/
  W : Set (Fin n → ℂ)
  /-- the chart cutoff -/
  ρ : (Fin n → ℂ) → ℝ
  isOpen : IsOpen W
  sub : haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩; W ⊆ secDom hq (q x)
  smooth : ContDiff ℝ ∞ ρ
  compact : HasCompactSupport ρ
  supp : tsupport ρ ⊆ W
  range01 : ∀ z, ρ z ∈ Icc (0 : ℝ) 1

namespace SheetCut

variable {hq}

/-- The lifted cutoff on `X`. -/
def lift (S : SheetCut hq) : X → ℂ := lb hq S.x S.W (phC S.ρ)

lemma tsupport_phC_sub (S : SheetCut hq) : tsupport (phC S.ρ) ⊆ S.W :=
  (tsupport_phC S.ρ).le.trans S.supp

include hΩ in
lemma niceX_lift (S : SheetCut hq) : NiceX hq S.lift :=
  niceX_lb hΩ hq S.isOpen S.sub S.tsupport_phC_sub
    ⟨Complex.ofRealCLM.contDiff.comp S.smooth, S.compact.comp_left Complex.ofReal_zero⟩

end SheetCut

include hΩ in
/-- **Finitely many sheets with cutoffs covering a compact set.** -/
lemma exists_sheet_cover {L : Set X} (hL : IsCompact L) :
    ∃ (m : ℕ) (S : Fin m → SheetCut hq), ∀ y ∈ L, ∃ i, ∀ᶠ y' in 𝓝 y, (S i).lift y' = 1 := by
  classical
  -- a sheet cutoff around each point
  have hloc : ∀ y : X, ∃ S : SheetCut hq, ∀ᶠ y' in 𝓝 y, S.lift y' = 1 := by
    intro y
    haveI : Nonempty (q ⁻¹' {q y}) := ⟨⟨y, rfl⟩⟩
    set W := secDom hq (q y)
    have hW : IsOpen W := isOpen_secDom hΩ hq (q y)
    have hyW : (q y : Fin n → ℂ) ∈ W := mem_secDom hq (q y)
    obtain ⟨ρ, hρ, hρc, hρW, hρ1, hρ01⟩ := exists_cutoff hW (isCompact_singleton (x := (q y : Fin n → ℂ)))
      (singleton_subset_iff.2 hyW)
    refine ⟨⟨y, W, ρ, hW, subset_rfl, hρ, hρc, hρW, hρ01⟩, ?_⟩
    have h1 : ∀ᶠ z in 𝓝 (q y : Fin n → ℂ), ρ z = 1 := by
      rwa [nhdsSet_singleton] at hρ1
    have hs : sheet hq y W ∈ 𝓝 y :=
      (isOpen_sheet hΩ hq hW subset_rfl).mem_nhds ⟨_, hyW, sec_self hq y⟩
    have hqc : Continuous fun y : X => (q y : Fin n → ℂ) :=
      continuous_subtype_val.comp hq.continuous
    filter_upwards [hs, hqc.continuousAt.eventually h1] with y' hy'1 hy'2
    change lb hq y W (phC ρ) y' = 1
    rw [lb_of_mem hq hy'1]
    simp [phC, hy'2]
  choose S hS using hloc
  -- finite subcover
  obtain ⟨t, ht⟩ := hL.elim_nhds_subcover (fun y => interior {y' | (S y).lift y' = 1})
    fun y _ => interior_mem_nhds.2 (hS y)
  refine ⟨t.card, fun i => S (t.equivFin.symm i), fun y hy => ?_⟩
  obtain ⟨y₀, hy₀, hyin⟩ := mem_iUnion₂.1 (ht.2 hy)
  refine ⟨t.equivFin ⟨y₀, hy₀⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact mem_interior_iff_mem_nhds.1 hyin

variable {hq}

/-- The lifted cutoffs, indexed by `ℕ` (zero past `m`). -/
def aCut {m : ℕ} (S : Fin m → SheetCut hq) (l : ℕ) (y : X) : ℂ :=
  if h : l < m then (S ⟨l, h⟩).lift y else 0

/-- The partition functions. -/
def chi {m : ℕ} (S : Fin m → SheetCut hq) (i : ℕ) (y : X) : ℂ :=
  aCut S i y * ∏ l ∈ Finset.range i, (1 - aCut S l y)

include hΩ in
lemma smoothX_aCut {m : ℕ} (S : Fin m → SheetCut hq) (l : ℕ) : SmoothX hq (aCut S l) := by
  by_cases h : l < m
  · have : aCut S l = (S ⟨l, h⟩).lift := by funext y; simp [aCut, h]
    rw [this]; exact ((S ⟨l, h⟩).niceX_lift hΩ).1
  · have : aCut S l = fun _ => 0 := by funext y; simp [aCut, h]
    rw [this]; exact fun y => contDiffAt_const

include hΩ in
lemma niceX_chi {m : ℕ} (S : Fin m → SheetCut hq) (i : Fin m) : NiceX hq (chi S i) := by
  have ha : aCut S i = (S i).lift := by funext y; simp [aCut]
  refine NiceX.mul_right hq ?_ ?_
  · rw [ha]; exact (S i).niceX_lift hΩ
  · intro y
    exact contDiffAt_prod fun l _ => contDiffAt_const.sub (smoothX_aCut hΩ S l y)

lemma sum_range_chi {m : ℕ} (S : Fin m → SheetCut hq) (y : X) (N : ℕ) :
    ∑ i ∈ Finset.range N, chi S i y = 1 - ∏ l ∈ Finset.range N, (1 - aCut S l y) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.prod_range_succ, chi]
    ring

/-- **The partition sums to `1 - ∏ (1 - lb ρ_l)`.** -/
lemma sum_chi {m : ℕ} (S : Fin m → SheetCut hq) (y : X) :
    ∑ i : Fin m, chi S i y = 1 - ∏ l ∈ Finset.range m, (1 - aCut S l y) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => chi S i y), sum_range_chi]

lemma sum_chi_eventually_one {m : ℕ} (S : Fin m → SheetCut hq) {y : X} {i : Fin m}
    (h : ∀ᶠ y' in 𝓝 y, (S i).lift y' = 1) : ∀ᶠ y' in 𝓝 y, ∑ i : Fin m, chi S i y' = 1 := by
  filter_upwards [h] with y' hy'
  rw [sum_chi, Finset.prod_eq_zero (Finset.mem_range.2 i.2)
    (by simp [aCut, hy']), sub_zero]

end RDom

end StableAdams.EtaleHomotopyType
