module

public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Topology.Algebra.Module.ModuleTopology

@[expose] public section

/-!
# Finite simplicial complexes in their standard realization

An `OSC` is a finite abstract simplicial complex; its realization `real` is the set of
probability vectors `t : V → ℝ` whose support is a face. It is compact (`isCompact_real`).

At a vertex, the open stars `star v r = {t : 1 - r < t v}` are star-convex about the vertex, so
they form a basis of contractible open neighbourhoods (`vertex_contractible_basis`).
-/

noncomputable section

open Set Topology Filter Metric

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

/-- A finite abstract simplicial complex. -/
structure OSC where
  /-- Vertices. -/
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  /-- Faces (nonempty, closed under nonempty subsets). -/
  faces : Set (Finset V)
  down : ∀ σ ∈ faces, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ faces
  ne : ∀ σ ∈ faces, σ.Nonempty

attribute [instance] OSC.fin OSC.dec

namespace OSC

variable (L : OSC)

/-- The support of a coordinate vector. -/
def supp (t : L.V → ℝ) : Finset L.V := Finset.univ.filter fun v => t v ≠ 0

/-- The standard realization `|L|`. -/
def real : Set (L.V → ℝ) := {t | (∀ v, 0 ≤ t v) ∧ ∑ v, t v = 1 ∧ L.supp t ∈ L.faces}

/-- The open simplex of a face. -/
def openSimplex (σ : Finset L.V) : Set (L.V → ℝ) := {t | t ∈ L.real ∧ L.supp t = σ}

/-- The closed simplex of a face. -/
def closedSimp (σ : Finset L.V) : Set (L.V → ℝ) :=
  {t | (∀ v, 0 ≤ t v) ∧ ∑ v, t v = 1 ∧ ∀ v, v ∉ σ → t v = 0}

lemma mem_supp {t : L.V → ℝ} {v : L.V} : v ∈ L.supp t ↔ t v ≠ 0 := by simp [supp]

lemma supp_nonempty {t : L.V → ℝ} (h : ∑ v, t v = 1) : (L.supp t).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have : ∀ v, t v = 0 := fun v => by
    by_contra hv; have := (L.mem_supp).2 hv; rw [hne] at this; simp at this
  simp [this] at h

lemma real_eq_iUnion : L.real = ⋃ σ ∈ L.faces, L.closedSimp σ := by
  ext t
  simp only [real, closedSimp, mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨h0, h1, hf⟩
    exact ⟨L.supp t, hf, h0, h1, fun v hv => by
      by_contra h; exact hv ((L.mem_supp).2 h)⟩
  · rintro ⟨σ, hσ, h0, h1, hz⟩
    refine ⟨h0, h1, L.down σ hσ _ (fun v hv => ?_) (L.supp_nonempty h1)⟩
    by_contra h; exact (L.mem_supp).1 hv (hz v h)

lemma isCompact_closedSimp (σ : Finset L.V) : IsCompact (L.closedSimp σ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed {a : L.V → ℝ | ∀ v, 0 ≤ a v} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    have h2 : IsClosed {a : L.V → ℝ | ∑ v, a v = 1} :=
      isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
    have h3 : IsClosed {a : L.V → ℝ | ∀ v, v ∉ σ → a v = 0} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const
    have : L.closedSimp σ = {a : L.V → ℝ | ∀ v, 0 ≤ a v} ∩ ({a | ∑ v, a v = 1} ∩
        {a | ∀ v, v ∉ σ → a v = 0}) := by
      ext; simp [closedSimp]
    rw [this]; exact h1.inter (h2.inter h3)
  · refine (Metric.isBounded_closedBall (x := (0 : L.V → ℝ)) (r := 1)).subset fun t ht => ?_
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (ht.1 v), ← ht.2.1]
    exact Finset.single_le_sum (fun w _ => ht.1 w) (Finset.mem_univ v)

lemma isCompact_real : IsCompact L.real := by
  rw [real_eq_iUnion]
  exact (Set.toFinite L.faces).isCompact_biUnion fun σ _ => L.isCompact_closedSimp σ

/-- The vertex point. -/
def vtx (v : L.V) : L.V → ℝ := Pi.single v 1

lemma vtx_mem {v : L.V} (hv : {v} ∈ L.faces) : L.vtx v ∈ L.real := by
  refine ⟨fun w => ?_, by simp [vtx], ?_⟩
  · by_cases h : w = v
    · subst h; simp [vtx]
    · simp [vtx, Pi.single_apply, h]
  · convert hv using 1
    ext w
    by_cases h : w = v <;> simp [mem_supp, vtx, Pi.single_apply, h]

/-- The open star of a vertex of size `r`. -/
def star (v : L.V) (r : ℝ) : Set (L.V → ℝ) := {t | t ∈ L.real ∧ 1 - r < t v}

lemma coord_le_one {t : L.V → ℝ} (ht : t ∈ L.real) (v : L.V) : t v ≤ 1 := by
  rw [← ht.2.1]; exact Finset.single_le_sum (fun w _ => ht.1 w) (Finset.mem_univ v)

lemma starConvex_star (v : L.V) {r : ℝ} (hr1 : r ≤ 1) :
    StarConvex ℝ (L.vtx v) (L.star v r) := by
  intro t ⟨ht, htv⟩ a b ha hb hab
  have htv0 : 0 < t v := lt_of_le_of_lt (by linarith) htv
  set p := a • L.vtx v + b • t
  have hp : ∀ w, p w = a * L.vtx v w + b * t w := fun w => by simp [p]
  have hpv : p v = a + b * t v := by rw [hp]; simp [vtx]
  refine ⟨⟨fun w => by rw [hp]; exact add_nonneg (mul_nonneg ha (by
      by_cases h : w = v
      · subst h; simp [vtx]
      · simp [vtx, Pi.single_apply, h])) (mul_nonneg hb (ht.1 w)), ?_, ?_⟩, ?_⟩
  · simp only [hp, Finset.sum_add_distrib, ← Finset.mul_sum, ht.2.1]
    simp [vtx, hab]
  · refine L.down _ ht.2.2 _ (fun w hw => ?_) (L.supp_nonempty ?_)
    · rw [mem_supp] at hw ⊢
      intro htw
      by_cases h : w = v
      · subst h; exact htv0.ne' htw
      · apply hw; rw [hp]; simp [vtx, Pi.single_apply, h, htw]
    · simp only [hp, Finset.sum_add_distrib, ← Finset.mul_sum, ht.2.1]
      simp [vtx, hab]
  · rw [hpv]
    have := L.coord_le_one ht v
    nlinarith

lemma star_subset_ball (v : L.V) (r : ℝ) : L.star v r ⊆ closedBall (L.vtx v) r := by
  intro t ⟨ht, htv⟩
  rw [mem_closedBall, dist_pi_le_iff (by linarith [L.coord_le_one ht v])]
  intro w
  rw [Real.dist_eq]
  by_cases h : w = v
  · subst h
    simp only [vtx, Pi.single_eq_same]
    rw [abs_of_nonpos (by linarith [L.coord_le_one ht w])]; linarith
  · simp only [vtx, Pi.single_apply, h, ite_false, sub_zero, abs_of_nonneg (ht.1 w)]
    have hsum : t w + t v ≤ 1 := by
      rw [← ht.2.1, ← Finset.sum_pair h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => ht.1 u
    linarith

/-- **Contractible open stars at a vertex.** For every neighbourhood `U` of a vertex point in the
realization there is an open, contractible neighbourhood inside `U`. -/
theorem vertex_contractible_basis {v : L.V} (hv : {v} ∈ L.faces) :
    (𝓝 (⟨L.vtx v, L.vtx_mem hv⟩ : L.real)).HasBasis
      (fun s : Set L.real => s ∈ 𝓝 (⟨L.vtx v, L.vtx_mem hv⟩ : L.real) ∧ ContractibleSpace s) id := by
  rw [hasBasis_self]
  intro U hU
  obtain ⟨V₀, hV₀, hVU⟩ : ∃ V₀ ∈ 𝓝 (L.vtx v), Subtype.val ⁻¹' V₀ ⊆ U := by
    rw [nhds_subtype, mem_comap] at hU
    obtain ⟨V₀, hV₀, h⟩ := hU
    exact ⟨V₀, hV₀, h⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV₀
  set r := min (ε / 2) 1
  have hr0 : 0 < r := lt_min (by linarith) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  set s : Set L.real := Subtype.val ⁻¹' L.star v r
  have hsub : s ⊆ U := by
    intro t ht
    apply hVU
    apply hball
    have := L.star_subset_ball v r ht
    rw [mem_closedBall] at this
    rw [mem_ball]
    exact lt_of_le_of_lt this (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hopen : IsOpen s := by
    have : s = Subtype.val ⁻¹' {t : L.V → ℝ | 1 - r < t v} := by
      ext t; simp [s, star, t.2]
    rw [this]
    exact (isOpen_lt continuous_const (continuous_apply v)).preimage continuous_subtype_val
  have hmem : (⟨L.vtx v, L.vtx_mem hv⟩ : L.real) ∈ s := ⟨L.vtx_mem hv, by simp [vtx]; linarith⟩
  have hc : ContractibleSpace (L.star v r) :=
    (L.starConvex_star v hr1).contractibleSpace ⟨_, hmem.1, hmem.2⟩
  let e : s ≃ₜ L.star v r :=
    { toFun := fun t => ⟨t.1.1, t.2⟩
      invFun := fun t => ⟨⟨t.1, t.2.1⟩, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨s, hopen.mem_nhds hmem, e.contractibleSpace, hsub⟩

end OSC

end StableAdams.ConnectiveComplexKTheory.SingularLocal
