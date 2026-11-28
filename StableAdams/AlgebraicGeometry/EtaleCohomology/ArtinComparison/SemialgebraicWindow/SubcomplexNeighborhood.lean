module

public import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
public import StableAdams.Geometry.RealAlgebraic.Triangulation.SimplicialComplex
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.RetractVanishing
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cofinal deformation neighbourhoods of a marked subcomplex

For a finite simplicial complex `L` (`OSC`) and a set `M` of marked vertices, let
`|L|_M = {t ∈ |L| | supp t ⊆ M}` and `s(t) = ∑_{v ∈ M} t_v`. For `0 < ε ≤ 1` the set `N_ε = {t ∈ |L| | 1 - ε < s(t)}`
is open in `|L|`, contains `|L|_M`, and deformation retracts onto it by
`r(t)_v = t_v / s(t)` (`v ∈ M`), `r(t)_v = 0` (`v ∉ M`), `H(τ, t) = (1 - τ) t + τ r(t)`, fixing `|L|_M` pointwise;
along `H` the mass does not decrease, so `H` stays in `N_ε`. Since `‖t - r(t)‖_∞ ≤ (1 - s)/s`, the `N_ε` are cofinal
among neighbourhoods of the compact set `|L|_M`: no barycentric subdivision is needed for cofinality (a full
subcomplex is identified with `|L|_M` after one subdivision). The empty marked set gives `N_ε = |L|_M = ∅`.

* `vmass`, `markedSet`, `massNbhd`, `massRetr` with their basic properties;
* `massRetr_mem`, `massRetr_of_marked`, `mix_mem_massNbhd`, `dist_massRetr_le`;
* `markedR`, `nbhdR` (as subsets of the space `|L|`), `retrR`, `homR`: the retraction data of `restrict_zero_of_retract`;
* **`marked_restrict_zero`**: a `ConstCoh` class on `|L|` vanishing on `|L|_M` vanishes on every `N_ε`;
* **`exists_massNbhd_subset`**: cofinality, `∀ O` open containing `|L|_M`, `∃ ε ∈ (0, 1]`, `N_ε ⊆ O`.
-/

noncomputable section

open Set Topology StableAdams.ConnectiveComplexKTheory.SingularLocal

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable (L : OSC) (M : Finset L.V)

/-- The marked mass `∑_{v ∈ M} t_v`. -/
def vmass (t : L.V → ℝ) : ℝ := ∑ v ∈ M, t v

/-- Points of `|L|` supported on marked vertices. -/
def markedSet : Set (L.V → ℝ) := {t | t ∈ L.real ∧ L.supp t ⊆ M}

/-- The mass neighbourhood `N_ε`. -/
def massNbhd (ε : ℝ) : Set (L.V → ℝ) := {t | t ∈ L.real ∧ 1 - ε < vmass L M t}

/-- The normalized marked part. -/
def massRetr (t : L.V → ℝ) : L.V → ℝ := fun v => if v ∈ M then t v / vmass L M t else 0

variable {L M}

lemma continuous_vmass : Continuous (vmass L M) := continuous_finsetSum _ fun v _ => continuous_apply v

lemma vmass_le_one {t : L.V → ℝ} (ht : t ∈ L.real) : vmass L M t ≤ 1 := by
  rw [← ht.2.1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => ht.1 v

lemma eq_zero_of_not_mem {t : L.V → ℝ} (ht : L.supp t ⊆ M) {v : L.V} (hv : v ∉ M) : t v = 0 := by
  by_contra h
  exact hv (ht ((L.mem_supp).2 h))

lemma vmass_eq_one {t : L.V → ℝ} (ht : t ∈ markedSet L M) : vmass L M t = 1 := by
  rw [← ht.1.2.1, vmass]
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => eq_zero_of_not_mem ht.2 hv

lemma markedSet_subset_massNbhd {ε : ℝ} (hε : 0 < ε) : markedSet L M ⊆ massNbhd L M ε :=
  fun t ht => ⟨ht.1, by rw [vmass_eq_one ht]; linarith⟩

lemma supp_massRetr (t : L.V → ℝ) (hm : vmass L M t ≠ 0) : L.supp (massRetr L M t) = L.supp t ∩ M := by
  ext v
  simp only [Finset.mem_inter, L.mem_supp, massRetr]
  split_ifs with hv
  · simp [hv, hm]
  · simp [hv]

/-- **The normalized marked part lies in `|L|_M`.** -/
theorem massRetr_mem {t : L.V → ℝ} (ht : t ∈ L.real) (hm : 0 < vmass L M t) :
    massRetr L M t ∈ markedSet L M := by
  have hm0 : vmass L M t ≠ 0 := hm.ne'
  have hsupp := supp_massRetr t hm0
  refine ⟨⟨fun v => ?_, ?_, ?_⟩, ?_⟩
  · simp only [massRetr]; split_ifs
    · exact div_nonneg (ht.1 v) hm.le
    · exact le_refl 0
  · simp only [massRetr]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div]
    exact div_self hm0
  · rw [hsupp]
    refine L.down _ ht.2.2 _ Finset.inter_subset_left ?_
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hm0
    refine Finset.sum_eq_zero fun v hv => ?_
    by_contra h
    have : v ∈ L.supp t ∩ M := Finset.mem_inter.2 ⟨(L.mem_supp).2 h, hv⟩
    rw [hne] at this; simp at this
  · rw [hsupp]; exact Finset.inter_subset_right

/-- **The normalization fixes `|L|_M`.** -/
theorem massRetr_of_marked {t : L.V → ℝ} (ht : t ∈ markedSet L M) : massRetr L M t = t := by
  funext v
  simp only [massRetr, vmass_eq_one ht, div_one]
  split_ifs with hv
  · rfl
  · exact (eq_zero_of_not_mem ht.2 hv).symm

lemma vmass_massRetr {t : L.V → ℝ} (ht : t ∈ L.real) (hm : 0 < vmass L M t) : vmass L M (massRetr L M t) = 1 :=
  vmass_eq_one (massRetr_mem ht hm)

/-- **The straight-line homotopy stays in `N_ε`.** -/
theorem mix_mem_massNbhd {ε : ℝ} {t : L.V → ℝ} (ht : t ∈ massNbhd L M ε) (hε : ε ≤ 1) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) : (1 - τ) • t + τ • massRetr L M t ∈ massNbhd L M ε := by
  have hm : 0 < vmass L M t := by have := ht.2; linarith
  have hr := massRetr_mem ht.1 hm
  have hval : ∀ v, ((1 - τ) • t + τ • massRetr L M t) v = (1 - τ) * t v + τ * massRetr L M t v := fun v => by
    simp
  have hsub : L.supp ((1 - τ) • t + τ • massRetr L M t) ⊆ L.supp t := by
    intro v hv
    rw [L.mem_supp] at hv ⊢
    intro h0
    apply hv
    rw [hval]
    have : massRetr L M t v = 0 := by simp [massRetr, h0]
    rw [h0, this]; ring
  have hsum : ∑ v, ((1 - τ) • t + τ • massRetr L M t) v = 1 := by
    simp only [hval, Finset.sum_add_distrib, ← Finset.mul_sum, ht.1.2.1, hr.1.2.1]; ring
  have hmass : vmass L M ((1 - τ) • t + τ • massRetr L M t) = (1 - τ) * vmass L M t + τ := by
    simp only [vmass, hval, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ v ∈ M, massRetr L M t v) = vmass L M (massRetr L M t) from rfl, vmass_massRetr ht.1 hm, mul_one]
  refine ⟨⟨fun v => ?_, hsum, L.down _ ht.1.2.2 _ hsub (L.supp_nonempty hsum)⟩, ?_⟩
  · rw [hval]; exact add_nonneg (mul_nonneg (by linarith) (ht.1.1 v)) (mul_nonneg hτ0 (hr.1.1 v))
  · rw [hmass]
    have h1 := vmass_le_one (M := M) ht.1
    have h2 := ht.2
    nlinarith

/-- **Distance from the normalization.** -/
theorem dist_massRetr_le {t : L.V → ℝ} (ht : t ∈ L.real) (hm : 0 < vmass L M t) (v : L.V) :
    |t v - massRetr L M t v| ≤ (1 - vmass L M t) / vmass L M t := by
  have hle := vmass_le_one (M := M) ht
  simp only [massRetr]
  split_ifs with hv
  · have htv : t v ≤ 1 := L.coord_le_one ht v
    have h0 := ht.1 v
    rw [show t v - t v / vmass L M t = -(t v * ((1 - vmass L M t) / vmass L M t)) by field_simp; ring, abs_neg,
      abs_of_nonneg (mul_nonneg h0 (div_nonneg (by linarith) hm.le))]
    calc t v * ((1 - vmass L M t) / vmass L M t) ≤ 1 * ((1 - vmass L M t) / vmass L M t) :=
          mul_le_mul_of_nonneg_right htv (div_nonneg (by linarith) hm.le)
      _ = _ := one_mul _
  · rw [sub_zero, abs_of_nonneg (ht.1 v)]
    have hsum : t v + vmass L M t ≤ 1 := by
      rw [← ht.2.1, vmass, ← Finset.sum_insert hv]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ => ht.1 w
    rw [le_div_iff₀ hm]
    nlinarith

lemma isCompact_markedSet : IsCompact (markedSet L M) := by
  have : markedSet L M = L.real ∩ ⋂ v ∈ (Finset.univ \ M : Finset L.V), {t | t v = 0} := by
    ext t
    simp only [markedSet, mem_inter_iff, mem_iInter, mem_ofPred_eq, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun v hv => eq_zero_of_not_mem h2 hv⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun v hv => ?_⟩
      by_contra hvM
      exact (L.mem_supp).1 hv (h2 v hvM)
  rw [this]
  exact L.isCompact_real.inter_right (isClosed_biInter fun v _ => isClosed_eq (continuous_apply v) continuous_const)

/-- **Cofinality: the `N_ε` shrink into every open neighbourhood of `|L|_M`.** -/
theorem exists_massNbhd_subset {O : Set (L.V → ℝ)} (hO : IsOpen O) (hMO : markedSet L M ⊆ O) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ massNbhd L M ε ⊆ O := by
  obtain ⟨δ, hδ, hδO⟩ := isCompact_markedSet.exists_thickening_subset_open hO hMO
  refine ⟨min (1 / 2) (δ / 4), lt_min (by norm_num) (by linarith), (min_le_left _ _).trans (by norm_num),
    fun t ht => ?_⟩
  set ε := min (1 / 2) (δ / 4)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεδ : ε ≤ δ / 4 := min_le_right _ _
  have hm : 1 - ε < vmass L M t := ht.2
  have hm0 : 0 < vmass L M t := by linarith
  apply hδO
  rw [Metric.mem_thickening_iff]
  refine ⟨massRetr L M t, massRetr_mem ht.1 hm0, ?_⟩
  have hbound : (1 - vmass L M t) / vmass L M t < δ := by
    rw [div_lt_iff₀ hm0]; nlinarith
  refine (dist_pi_lt_iff hδ).2 fun v => ?_
  rw [Real.dist_eq]
  exact (dist_massRetr_le ht.1 hm0 v).trans_lt hbound

/-! ### The retraction data on the space `|L|` -/

/-- `|L|_M` as a subset of `|L|`. -/
def markedR (L : OSC) (M : Finset L.V) : Set (TopCat.of L.real) := {x | x.1 ∈ markedSet L M}

/-- `N_ε` as a subset of `|L|`. -/
def nbhdR (L : OSC) (M : Finset L.V) (ε : ℝ) : Set (TopCat.of L.real) := {x | x.1 ∈ massNbhd L M ε}

lemma markedR_subset {ε : ℝ} (hε : 0 < ε) : markedR L M ⊆ nbhdR L M ε :=
  fun _ hx => markedSet_subset_massNbhd hε hx

lemma isOpen_nbhdR (ε : ℝ) : IsOpen (nbhdR L M ε) := by
  have : nbhdR L M ε = {x : TopCat.of L.real | 1 - ε < vmass L M x.1} := by
    ext x; exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  rw [this]
  exact isOpen_lt continuous_const (continuous_vmass.comp continuous_subtype_val)

lemma continuousOn_massRetr : ContinuousOn (massRetr L M) {t | 0 < vmass L M t} := by
  refine continuousOn_pi.2 fun v => ?_
  simp only [massRetr]
  split_ifs
  · exact (continuous_apply v).continuousOn.div continuous_vmass.continuousOn fun t ht => (ne_of_gt ht)
  · exact continuousOn_const

/-- The retraction `N_ε → |L|_M`. -/
def retrR {ε : ℝ} (hε1 : ε ≤ 1) : C(nbhdR L M ε, markedR L M) where
  toFun x := ⟨⟨massRetr L M x.1.1, (massRetr_mem x.2.1 (by have := x.2.2; linarith)).1⟩,
    massRetr_mem x.2.1 (by have := x.2.2; linarith)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine continuousOn_massRetr.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun x => ?_
    show 0 < vmass L M x.1.1
    have := x.2.2; linarith

lemma retrR_incl {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (a : markedR L M) :
    retrR hε1 (Set.inclusion (markedR_subset hε) a) = a :=
  Subtype.ext (Subtype.ext (massRetr_of_marked a.2))

/-- The straight-line homotopy from the identity of `N_ε` to `i ∘ r`. -/
def homR {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ContinuousMap.Homotopy (ContinuousMap.id (nbhdR L M ε))
      ((⟨Set.inclusion (markedR_subset hε), continuous_inclusion (markedR_subset hε)⟩ :
        C(markedR L M, nbhdR L M ε)).comp (retrR hε1)) where
  toFun q := ⟨⟨(1 - (q.1 : ℝ)) • q.2.1.1 + (q.1 : ℝ) • massRetr L M q.2.1.1,
      (mix_mem_massNbhd q.2.2 hε1 q.1.2.1 q.1.2.2).1⟩, mix_mem_massNbhd q.2.2 hε1 q.1.2.1 q.1.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hr : Continuous fun q : unitInterval × nbhdR L M ε => massRetr L M q.2.1.1 :=
      continuousOn_massRetr.comp_continuous
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)) fun q => by
          show 0 < vmass L M q.2.1.1
          have := q.2.2.2; linarith
    have ht : Continuous fun q : unitInterval × nbhdR L M ε => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add (ht.smul hr)
  map_zero_left x := by
    apply Subtype.ext; apply Subtype.ext
    simp
  map_one_left x := by
    apply Subtype.ext; apply Subtype.ext
    simp [retrR]

/-- **A class on `|L|` vanishing on `|L|_M` vanishes on every `N_ε`.** -/
theorem marked_restrict_zero (k : Type) [Field k] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ)
    (c : StableAdams.EtaleHomotopyType.ConstCoh.H k (TopCat.toSSet.obj (TopCat.of L.real)) n)
    (hc : StableAdams.EtaleHomotopyType.ConstCoh.Hmap k (TopCat.toSSet.map (inclU (markedR L M))) n c = 0) :
    StableAdams.EtaleHomotopyType.ConstCoh.Hmap k (TopCat.toSSet.map (inclU (nbhdR L M ε))) n c = 0 :=
  restrict_zero_of_retract (markedR_subset hε) k (retrR hε1) (retrR_incl hε hε1) (homR hε hε1) n c hc

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
