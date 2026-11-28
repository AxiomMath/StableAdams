module

public import StableAdams.AlgebraicTopology.SimplicialComplex.Realization.WeakTopology
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientMapProd
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The weak and metric realizations of a simplicial complex

* `pOf : C(Pm K, Pw K)`, `p(x)_j = max(0, x_j - M(x)/2) / Σ_v max(0, x_v - M(x)/2)` with
  `M(x) = max_v x_v` (`mx`), is continuous; with the identity `i = toPmC : C(Pw K, Pm K)` it
  forms a homotopy equivalence: `homM` and `homW` are homotopies from `i ∘ p` and `p ∘ i` to the
  identities, both straight interpolations (`homM_apply`, `homW_apply`), and `i`, `p` and both
  homotopies at every time keep a point with support in a subcomplex inside that subcomplex
  (`weakMetricEquiv_preserves`).
* `S j` (open stars), `W = ⋃ j, S j ×ˢ S j`, and the normalized-minimum interpolation
  `lam : C(W × I, Pm K)` from the first to the second endpoint (`lam_zero`, `lam_one`), constant on
  the diagonal (`lam_diag`), with every open star convex (`lam_mem_S`) and every subcomplex
  preserved (`lam_support_mem`).
-/

open Set Topology Function Metric

open scoped Classical unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Realization

/-! ### Generic finite-support estimates -/

section Generic

variable {J : Type u}

/-- The total mass `Σ_j a_j` of a finitely supported function. -/
def tot (a : J →₀ ℝ) : ℝ := a.sum fun _ c => c

theorem tot_eq {a : J →₀ ℝ} {s : Finset J} (h : a.support ⊆ s) : tot a = ∑ j ∈ s, a j :=
  Finsupp.sum_of_support_subset _ h _ (fun _ _ => rfl)

theorem tot_le_add_l1norm (a b : J →₀ ℝ) : tot a ≤ tot b + l1norm (a - b) := by
  have ha : a.support ⊆ a.support ∪ b.support := Finset.subset_union_left
  have hb : b.support ⊆ a.support ∪ b.support := Finset.subset_union_right
  rw [tot_eq ha, tot_eq hb, l1norm_eq (Finsupp.support_sub (f := a) (g := b)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by
    rw [Finsupp.sub_apply]; linarith [le_abs_self (a j - b j)]

theorem l1norm_sub_le {a b c d : J →₀ ℝ} (h : ∀ j, |a j - b j| ≤ |c j| + |d j|) :
    l1norm (a - b) ≤ l1norm c + l1norm d := by
  set s := a.support ∪ b.support ∪ c.support ∪ d.support
  have h1 : (a - b).support ⊆ s := Finsupp.support_sub.trans (fun j hj => by
    simp only [s, Finset.mem_union] at hj ⊢; tauto)
  have h2 : c.support ⊆ s := fun j hj => by simp only [s, Finset.mem_union]; tauto
  have h3 : d.support ⊆ s := fun j hj => by simp only [s, Finset.mem_union]; tauto
  rw [l1norm_eq h1, l1norm_eq h2, l1norm_eq h3, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [Finsupp.sub_apply]; exact h j

/-- `ℓ¹(J)` is a real vector space (the pointwise structure of `J →₀ ℝ`). -/
instance : Module ℝ (L1 J) := Finsupp.module J ℝ

theorem l1norm_smul (c : ℝ) (a : J →₀ ℝ) : l1norm (c • a) = |c| * l1norm a := by
  rw [l1norm_eq (Finsupp.support_smul.trans subset_rfl : (c • a).support ⊆ a.support),
    l1norm_eq subset_rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Finsupp.smul_apply, smul_eq_mul, abs_mul]

/-- `ℓ¹(J)` is a normed real vector space. -/
instance : NormedSpace ℝ (L1 J) where
  norm_smul_le c a := (l1norm_smul c (a : J →₀ ℝ)).le

theorem continuous_tot : Continuous fun a : L1 J => tot a :=
  (LipschitzWith.of_le_add (f := fun a : L1 J => tot a) fun a b => by
    rw [dist_eq_norm]; exact tot_le_add_l1norm a b).continuous

/-- The straight interpolation `(1 - t) a + t b`. -/
def seg (a b : J →₀ ℝ) (t : ℝ) : J →₀ ℝ := (1 - t) • a + t • b

theorem seg_apply (a b : J →₀ ℝ) (t : ℝ) (j : J) : seg a b t j = (1 - t) * a j + t * b j := by
  simp [seg]

theorem seg_zero (a b : J →₀ ℝ) : seg a b 0 = a := by ext j; simp [seg_apply]

theorem seg_one (a b : J →₀ ℝ) : seg a b 1 = b := by ext j; simp [seg_apply]

theorem seg_self (a : J →₀ ℝ) (t : ℝ) : seg a a t = a := by ext j; simp [seg_apply]; ring

theorem support_seg_subset (a b : J →₀ ℝ) (t : ℝ) :
    (seg a b t).support ⊆ a.support ∪ b.support :=
  Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)

theorem tot_seg (a b : J →₀ ℝ) (t : ℝ) : tot (seg a b t) = (1 - t) * tot a + t * tot b := by
  rw [tot_eq (support_seg_subset a b t), tot_eq (Finset.subset_union_left (s₂ := b.support)),
    tot_eq (Finset.subset_union_right (s₁ := a.support)), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => seg_apply a b t j

theorem seg_pos {a b : J →₀ ℝ} {j : J} (ha : 0 < a j) (hb : 0 < b j) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : 0 < seg a b t j := by
  rw [seg_apply]
  rcases lt_or_ge t 1 with h | h
  · nlinarith [mul_pos (sub_pos.2 h) ha, mul_nonneg h0 hb.le]
  · obtain rfl : t = 1 := le_antisymm h1 h
    simpa using hb

theorem ofFinsupp_seg (a b : J →₀ ℝ) (t : ℝ) :
    ofFinsupp (seg a b t) = (1 - t) • ofFinsupp a + t • ofFinsupp b := rfl

theorem continuous_seg {X : Type*} [TopologicalSpace X] {a b : X → J →₀ ℝ} {s : X → ℝ}
    (ha : Continuous fun x => ofFinsupp (a x)) (hb : Continuous fun x => ofFinsupp (b x))
    (hs : Continuous s) : Continuous fun x => ofFinsupp (seg (a x) (b x) (s x)) := by
  simp_rw [ofFinsupp_seg]
  exact ((continuous_const.sub hs).smul ha).add (hs.smul hb)

variable {K : SimplicialFiltration.AbstractSimplicialComplex J}

theorem isPoint_seg {a b : J →₀ ℝ} (ha : IsPoint K a) (hb : IsPoint K b) {G : Finset J}
    (hG : G ∈ K.faces) (haG : a.support ⊆ G) (hbG : b.support ⊆ G) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : IsPoint K (seg a b t) := by
  have hs : (seg a b t).sum (fun _ c => c) = 1 := by
    change tot _ = 1
    rw [tot_seg]
    change (1 - t) * a.sum (fun _ c => c) + t * b.sum (fun _ c => c) = 1
    rw [ha.2.1, hb.2.1]; ring
  refine ⟨fun j => ?_, hs, K.down_closed hG ((support_seg_subset a b t).trans
    (Finset.union_subset haG hbG)) (support_nonempty_of_sum hs)⟩
  rw [seg_apply]
  have := ha.1 j; have := hb.1 j
  have : 0 ≤ 1 - t := by linarith
  positivity

end Generic

/-! ### Points of the metric realization -/

section PmBasics

variable {J : Type u} {K : SimplicialFiltration.AbstractSimplicialComplex J}

/-- The coordinates of a point of `P_m(K)`. -/
def val (x : Pm K) : J →₀ ℝ := x.1

theorem Pm.ext' {x y : Pm K} (h : ∀ j, val x j = val y j) : x = y :=
  Subtype.ext (Finsupp.ext h)

theorem val_nonneg (x : Pm K) (j : J) : 0 ≤ val x j := x.2.1 j

theorem tot_val (x : Pm K) : tot (val x) = 1 := x.2.2.1

theorem support_val_mem (x : Pm K) : (val x).support ∈ K.faces := x.2.2.2

theorem support_val_nonempty (x : Pm K) : (val x).support.Nonempty :=
  support_nonempty_of_sum x.2.2.1

theorem val_pos_of_mem {x : Pm K} {j : J} (h : j ∈ (val x).support) : 0 < val x j :=
  lt_of_le_of_ne (val_nonneg x j) (Ne.symm (Finsupp.mem_support_iff.1 h))

theorem dist_eq_l1norm (x y : Pm K) : dist x y = l1norm (val x - val y) := dist_eq_norm x.1 y.1

theorem coord_le_add (x y : Pm K) (j : J) : val x j ≤ val y j + dist x y := by
  rw [dist_eq_l1norm]
  have := abs_le_l1norm (val x - val y) j
  rw [Finsupp.sub_apply] at this
  linarith [le_abs_self (val x j - val y j)]

theorem lipschitz_coord (j : J) : LipschitzWith 1 fun x : Pm K => val x j :=
  LipschitzWith.of_le_add fun x y => coord_le_add x y j

theorem continuous_coordPm (j : J) : Continuous fun x : Pm K => val x j :=
  (lipschitz_coord j).continuous

theorem continuous_valL1 : Continuous fun x : Pm K => ofFinsupp (val x) := continuous_subtype_val

end PmBasics

/-! ### The weak topology on products with a locally compact space -/

section WeakProduct

variable {J : Type u} {K : SimplicialFiltration.AbstractSimplicialComplex J}

variable (K) in
/-- The disjoint union of all closed face simplices, mapping onto `P_w(K)`. -/
def sigmaFace (p : Σ F : {F : Finset J // F ∈ K.faces}, stdSimplex ℝ F.1) : Pw K :=
  face K p.1.1 p.1.2 p.2

theorem isQuotientMap_sigmaFace : IsQuotientMap (sigmaFace K) := by
  refine ⟨isCoinducing_iff.mpr fun s => ?_, fun x =>
    ⟨⟨⟨x.1.support, x.2.2.2⟩, toSimplex x.1 x.2.1 x.2.2.1 subset_rfl⟩, face_toSimplex x.2.2.2 x subset_rfl⟩⟩
  rw [isOpen_sigma_iff, isOpen_iff]
  exact ⟨fun h F hF => h ⟨F, hF⟩, fun h F => h F.1 F.2⟩

/-- **`P_w(K) × T` has the final topology of the `Δ^F × T`** for locally compact `T`: a map out
of it is continuous as soon as it is continuous on every closed face simplex times `T`. -/
theorem continuous_of_face_prod {T Y : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    [TopologicalSpace Y] {f : Pw K × T → Y}
    (h : ∀ F (hF : F ∈ K.faces),
      Continuous fun p : stdSimplex ℝ F × T => f (face K F hF p.1, p.2)) : Continuous f := by
  refine continuous_of_prodMap_id (isQuotientMap_sigmaFace (K := K)) f ?_
  have hc : Continuous fun q : (Σ F : {F : Finset J // F ∈ K.faces}, stdSimplex ℝ F.1 × T) =>
      f (face K q.1.1 q.1.2 q.2.1, q.2.2) := continuous_sigma fun F => h F.1 F.2
  exact hc.comp (Homeomorph.sigmaProdDistrib
    (X := fun F : {F : Finset J // F ∈ K.faces} => stdSimplex ℝ F.1) (Y := T)).continuous

/-- A map into `P_w(K)` landing in the closed simplex of one face is continuous when its
coordinates on that face are. -/
theorem continuous_into_face {X : Type*} [TopologicalSpace X] {f : X → Pw K} {F : Finset J}
    (hF : F ∈ K.faces) (hsupp : ∀ x, (f x).1.support ⊆ F)
    (hc : ∀ j ∈ F, Continuous fun x => (f x).1 j) : Continuous f := by
  have : f = fun x => face K F hF (toSimplex (f x).1 (f x).2.1 (f x).2.2.1 (hsupp x)) :=
    funext fun x => (face_toSimplex hF (f x) (hsupp x)).symm
  rw [this]
  exact (continuous_face F hF).comp
    (Continuous.subtype_mk (continuous_pi fun i : F => hc i i.2) _)

end WeakProduct

/-! ### The reverse map `p : P_m(K) → P_w(K)` -/

section Reverse

variable {J : Type u} {K : SimplicialFiltration.AbstractSimplicialComplex J}

/-- `M(x) = max_v x_v`. -/
def mx (x : Pm K) : ℝ := (val x).support.sup' (support_val_nonempty x) (val x)

theorem exists_eq_mx (x : Pm K) : ∃ v ∈ (val x).support, val x v = mx x := by
  obtain ⟨v, hv, h⟩ := Finset.exists_mem_eq_sup' (support_val_nonempty x) (val x)
  exact ⟨v, hv, h.symm⟩

theorem mx_pos (x : Pm K) : 0 < mx x := by
  obtain ⟨v, hv, h⟩ := exists_eq_mx x
  rw [← h]; exact val_pos_of_mem hv

theorem le_mx (x : Pm K) (j : J) : val x j ≤ mx x := by
  by_cases hj : j ∈ (val x).support
  · exact Finset.le_sup' (val x) hj
  · rw [Finsupp.notMem_support_iff.1 hj]; exact (mx_pos x).le

theorem mx_le_add (x y : Pm K) : mx x ≤ mx y + dist x y := by
  obtain ⟨v, -, h⟩ := exists_eq_mx x
  rw [← h]
  linarith [coord_le_add x y v, le_mx y v]

/-- `|M(x) - M(y)| ≤ d₁(x, y)`. -/
theorem lipschitz_mx : LipschitzWith 1 (mx (K := K)) := LipschitzWith.of_le_add mx_le_add

theorem max_zero_sub_mx (x : Pm K) : max 0 ((0 : ℝ) - mx x / 2) = 0 :=
  max_eq_left (by linarith [mx_pos x])

/-- The numerator `max(0, x_j - M(x)/2)`. -/
def num (x : Pm K) : J →₀ ℝ :=
  Finsupp.mapRange (fun a => max 0 (a - mx x / 2)) (max_zero_sub_mx x) (val x)

theorem num_apply (x : Pm K) (j : J) : num x j = max 0 (val x j - mx x / 2) :=
  Finsupp.mapRange_apply

theorem num_nonneg (x : Pm K) (j : J) : 0 ≤ num x j := by rw [num_apply]; exact le_max_left _ _

theorem support_num_subset (x : Pm K) : (num x).support ⊆ (val x).support :=
  Finsupp.support_mapRange

/-- The denominator `Σ_v max(0, x_v - M(x)/2)`. -/
def den (x : Pm K) : ℝ := tot (num x)

theorem den_pos (x : Pm K) : 0 < den x := by
  obtain ⟨v, hv, h⟩ := exists_eq_mx x
  have hnv : num x v = mx x / 2 := by
    rw [num_apply, h, max_eq_right (by linarith [mx_pos x])]; ring
  rw [den, tot_eq (support_num_subset x)]
  have := Finset.single_le_sum (f := fun j => num x j) (fun j _ => num_nonneg x j) hv
  linarith [mx_pos x]

/-- The coordinates of `p(x)`. -/
def pVal (x : Pm K) : J →₀ ℝ := (den x)⁻¹ • num x

theorem pVal_apply (x : Pm K) (j : J) : pVal x j = num x j / den x := by
  rw [pVal, Finsupp.smul_apply, smul_eq_mul, div_eq_inv_mul]

theorem support_pVal_subset_num (x : Pm K) : (pVal x).support ⊆ (num x).support :=
  Finsupp.support_smul

theorem support_pVal_subset (x : Pm K) : (pVal x).support ⊆ (val x).support :=
  (support_pVal_subset_num x).trans (support_num_subset x)

theorem isPoint_pVal (x : Pm K) : IsPoint K (pVal x) := by
  have hs : (pVal x).sum (fun _ c => c) = 1 := by
    change tot _ = 1
    rw [tot_eq (support_pVal_subset_num x)]
    simp_rw [pVal_apply]
    rw [← Finset.sum_div, ← tot_eq subset_rfl]
    exact div_self (den_pos x).ne'
  refine ⟨fun j => ?_, hs, K.down_closed (support_val_mem x) (support_pVal_subset x)
    (support_nonempty_of_sum hs)⟩
  rw [pVal_apply]
  exact div_nonneg (num_nonneg x j) (den_pos x).le

/-- The underlying function of `p`. -/
def pFun (x : Pm K) : Pw K := ⟨pVal x, isPoint_pVal x⟩

theorem continuous_num_apply (j : J) : Continuous fun x : Pm K => num x j := by
  simp_rw [num_apply]
  exact continuous_const.max ((continuous_coordPm j).sub (lipschitz_mx.continuous.div_const 2))

/-- For `d₁(x, y) < M(x)/8` the numerator of `y` is supported in the support of `x`. -/
theorem support_num_local {x y : Pm K} (h : dist x y < mx x / 8) :
    (num y).support ⊆ (val x).support := by
  intro j hj
  have hn : num y j ≠ 0 := Finsupp.mem_support_iff.1 hj
  rw [num_apply] at hn
  have h1 : 0 < val y j - mx y / 2 := by
    by_contra hc
    exact hn (max_eq_left (not_lt.1 hc))
  have h2 := mx_le_add x y
  have h3 := coord_le_add y x j
  rw [dist_comm] at h3
  have h4 := mx_pos x
  exact Finsupp.mem_support_iff.2 (by linarith)

theorem continuous_pFun : Continuous (pFun (K := K)) := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  have hx0 : x0 ∈ ball x0 (mx x0 / 8) := mem_ball_self (by linarith [mx_pos x0])
  refine ContinuousOn.continuousAt ?_ (isOpen_ball.mem_nhds hx0)
  rw [continuousOn_iff_continuous_domRestrict]
  have hs : ∀ y : ball x0 (mx x0 / 8), (num y.1).support ⊆ (val x0).support := fun y =>
    support_num_local (by rw [dist_comm]; exact y.2)
  have hden : ∀ y : ball x0 (mx x0 / 8), den y.1 = ∑ v ∈ (val x0).support, num y.1 v :=
    fun y => tot_eq (hs y)
  refine continuous_into_face (support_val_mem x0)
    (fun y => (support_pVal_subset_num y.1).trans (hs y)) fun j _ => ?_
  change Continuous fun y : ball x0 (mx x0 / 8) => pVal y.1 j
  have : (fun y : ball x0 (mx x0 / 8) => pVal y.1 j) =
      fun y => num y.1 j / ∑ v ∈ (val x0).support, num y.1 v := by
    funext y
    rw [← hden]
    exact pVal_apply y.1 j
  rw [this]
  exact ((continuous_num_apply j).comp continuous_subtype_val).div
    (continuous_finsetSum _ fun v _ => (continuous_num_apply v).comp continuous_subtype_val)
    fun y => (hden y ▸ den_pos y.1).ne'

variable (K) in
/-- **The reverse map** `p : P_m(K) → P_w(K)`,
`p(x)_j = max(0, x_j - M(x)/2) / Σ_v max(0, x_v - M(x)/2)`. -/
def pOf : C(Pm K, Pw K) := ⟨pFun, continuous_pFun⟩

theorem support_pOf_subset (x : Pm K) : (pOf K x).1.support ⊆ (val x).support :=
  support_pVal_subset x

end Reverse

/-! ### The homotopy equivalence -/

section Equivalence

variable {J : Type u} (K : SimplicialFiltration.AbstractSimplicialComplex J)

/-- The identity `P_w(K) → P_m(K)` as a continuous map. -/
def toPmC : C(Pw K, Pm K) := ⟨toPm K, continuous_toPm K⟩

variable {K}

theorem continuous_pValL1 : Continuous fun x : Pm K => ofFinsupp (pVal x) :=
  continuous_subtype_val.comp ((continuous_toPm K).comp continuous_pFun)

/-- The straight homotopy on `P_m(K)` from `i ∘ p` to the identity. -/
def homM : ContinuousMap.Homotopy ((toPmC K).comp (pOf K)) (ContinuousMap.id (Pm K)) where
  toFun q := ⟨seg (pVal q.2) (val q.2) q.1, isPoint_seg (isPoint_pVal q.2) q.2.2
    (support_val_mem q.2) (support_pVal_subset q.2) subset_rfl q.1.2.1 q.1.2.2⟩
  continuous_toFun := Continuous.subtype_mk (continuous_seg (continuous_pValL1.comp continuous_snd)
    (continuous_valL1.comp continuous_snd) (continuous_subtype_val.comp continuous_fst)) _
  map_zero_left x := Pm.ext' fun j => by
    change seg (pVal x) (val x) 0 j = pVal x j
    rw [seg_zero]
  map_one_left x := Pm.ext' fun j => by
    change seg (pVal x) (val x) 1 j = val x j
    rw [seg_one]

/-- `homM` is the straight interpolation `(1 - t) p(x) + t x`. -/
theorem homM_apply (t : I) (x : Pm K) :
    val (homM (t, x)) = (1 - (t : ℝ)) • (pOf K x).1 + (t : ℝ) • val x := rfl

theorem support_homM_subset (t : I) (x : Pm K) :
    (val (homM (t, x))).support ⊆ (val x).support :=
  (support_seg_subset _ _ _).trans (Finset.union_subset (support_pVal_subset x) subset_rfl)

/-- The straight interpolation `(1 - t) p(x) + t x` on `P_w(K)`. -/
def homWFun (q : Pw K × I) : Pw K :=
  ⟨seg (pVal (toPm K q.1)) q.1.1 q.2, isPoint_seg (isPoint_pVal (toPm K q.1)) q.1.2
    q.1.2.2.2 (support_pVal_subset (toPm K q.1)) subset_rfl q.2.2.1 q.2.2.2⟩

theorem continuous_homWFun : Continuous (homWFun (K := K)) := by
  refine continuous_of_face_prod fun F hF => ?_
  refine continuous_into_face hF (fun p => (support_seg_subset _ _ _).trans
    (Finset.union_subset ((support_pVal_subset _).trans (support_ext_subset _ _))
      (support_ext_subset _ _))) fun j _ => ?_
  change Continuous fun p : stdSimplex ℝ F × I =>
    seg (pVal (toPm K (face K F hF p.1))) (face K F hF p.1).1 p.2 j
  simp_rw [seg_apply]
  have h1 : Continuous fun p : stdSimplex ℝ F × I => pVal (toPm K (face K F hF p.1)) j :=
    (continuous_coord j).comp (continuous_pFun.comp
      ((continuous_toPm K).comp ((continuous_face F hF).comp continuous_fst)))
  have h2 : Continuous fun p : stdSimplex ℝ F × I => (face K F hF p.1).1 j :=
    (continuous_coord j).comp ((continuous_face F hF).comp continuous_fst)
  have ht : Continuous fun p : stdSimplex ℝ F × I => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub ht).mul h1).add (ht.mul h2)

/-- The straight homotopy on `P_w(K)` from `p ∘ i` to the identity. -/
def homW : ContinuousMap.Homotopy ((pOf K).comp (toPmC K)) (ContinuousMap.id (Pw K)) where
  toFun q := homWFun (q.2, q.1)
  continuous_toFun := continuous_homWFun.comp continuous_swap
  map_zero_left _ := Subtype.ext (seg_zero _ _)
  map_one_left _ := Subtype.ext (seg_one _ _)

/-- `homW` is the straight interpolation `(1 - t) p(x) + t x`. -/
theorem homW_apply (t : I) (x : Pw K) :
    (homW (t, x)).1 = (1 - (t : ℝ)) • (pOf K (toPm K x)).1 + (t : ℝ) • x.1 := rfl

theorem support_homW_subset (t : I) (x : Pw K) : (homW (t, x)).1.support ⊆ x.1.support :=
  (support_seg_subset _ _ _).trans
    (Finset.union_subset (support_pVal_subset (toPm K x)) subset_rfl)

/-- Subcomplex preservation: `i`, `p` and both homotopies (at every time) keep a point with
support in a subcomplex `L` inside `L`. -/
theorem weakMetricEquiv_preserves (L : SimplicialFiltration.AbstractSimplicialComplex J) :
    (∀ x : Pw K, x.1.support ∈ L.faces → (val (toPm K x)).support ∈ L.faces) ∧
    (∀ x : Pm K, (val x).support ∈ L.faces → (pOf K x).1.support ∈ L.faces) ∧
    (∀ (t : I) (x : Pw K), x.1.support ∈ L.faces → (homW (t, x)).1.support ∈ L.faces) ∧
    (∀ (t : I) (x : Pm K), (val x).support ∈ L.faces → (val (homM (t, x))).support ∈ L.faces) :=
  ⟨fun _ hx => hx,
    fun x hx => L.down_closed hx (support_pOf_subset x) (support_nonempty_of_sum (pOf K x).2.2.1),
    fun t x hx => L.down_closed hx (support_homW_subset t x)
      (support_nonempty_of_sum (homW (t, x)).2.2.1),
    fun t x hx => L.down_closed hx (support_homM_subset t x)
      (support_nonempty_of_sum (homM (t, x)).2.2.1)⟩

end Equivalence

/-! ### The normalized-minimum local contraction -/

section Contraction

variable {J : Type u} {K : SimplicialFiltration.AbstractSimplicialComplex J}

variable (K) in
/-- The open star `S_j = {x : x_j > 0}`. -/
def S (j : J) : Set (Pm K) := {x | 0 < val x j}

theorem isOpen_S (j : J) : IsOpen (S K j) := isOpen_lt continuous_const (continuous_coordPm j)

variable (K) in
/-- `W = ⋃_j S_j × S_j`. -/
def W : Set (Pm K × Pm K) := ⋃ j, S K j ×ˢ S K j

theorem isOpen_W : IsOpen (W K) := isOpen_iUnion fun j => (isOpen_S j).prod (isOpen_S j)

theorem S_prod_subset_W (j : J) : S K j ×ˢ S K j ⊆ W K := subset_iUnion_of_subset j subset_rfl

/-- The coordinatewise minimum `m_j = min(x_j, y_j)`. -/
def mn (x y : Pm K) : J →₀ ℝ := Finsupp.zipWith min (min_self 0) (val x) (val y)

theorem mn_apply (x y : Pm K) (j : J) : mn x y j = min (val x j) (val y j) :=
  Finsupp.zipWith_apply

theorem mn_nonneg (x y : Pm K) (j : J) : 0 ≤ mn x y j := by
  rw [mn_apply]; exact le_min (val_nonneg x j) (val_nonneg y j)

theorem support_mn_left (x y : Pm K) : (mn x y).support ⊆ (val x).support := fun j hj => by
  rw [Finsupp.mem_support_iff, mn_apply] at hj
  rw [Finsupp.mem_support_iff]
  intro h; rw [h] at hj; exact hj (min_eq_left (val_nonneg y j))

theorem support_mn_right (x y : Pm K) : (mn x y).support ⊆ (val y).support := fun j hj => by
  rw [Finsupp.mem_support_iff, mn_apply] at hj
  rw [Finsupp.mem_support_iff]
  intro h; rw [h] at hj; exact hj (min_eq_right (val_nonneg x j))

theorem continuous_mn : Continuous fun q : Pm K × Pm K => ofFinsupp (mn q.1 q.2) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
  rw [dist_eq_norm]
  change l1norm (mn p.1 p.2 - mn q.1 q.2) ≤ _
  have h := l1norm_sub_le (a := mn p.1 p.2) (b := mn q.1 q.2) (c := val p.1 - val q.1)
    (d := val p.2 - val q.2) fun j => by
      rw [mn_apply, mn_apply, Finsupp.sub_apply, Finsupp.sub_apply]
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le_add_of_nonneg (abs_nonneg _)
        (abs_nonneg _))
  rw [← dist_eq_l1norm, ← dist_eq_l1norm] at h
  rw [Prod.dist_eq]
  push_cast
  linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2), le_max_right (dist p.1 q.1) (dist p.2 q.2)]

/-- `D = Σ_j m_j`. -/
def dmn (x y : Pm K) : ℝ := tot (mn x y)

theorem dmn_pos {x y : Pm K} (h : (x, y) ∈ W K) : 0 < dmn x y := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  have hm : 0 < mn x y j := by rw [mn_apply]; exact lt_min hj.1 hj.2
  have hjs : j ∈ (mn x y).support := Finsupp.mem_support_iff.2 hm.ne'
  rw [dmn, tot_eq subset_rfl]
  exact hm.trans_le (Finset.single_le_sum (f := fun j => mn x y j)
    (fun i _ => mn_nonneg x y i) hjs)

/-- The normalized minimum `μ = m / D`. -/
def mu (x y : Pm K) : J →₀ ℝ := (dmn x y)⁻¹ • mn x y

theorem mu_apply (x y : Pm K) (j : J) : mu x y j = min (val x j) (val y j) / dmn x y := by
  simp [mu, mn_apply, div_eq_inv_mul]

theorem support_mu_left (x y : Pm K) : (mu x y).support ⊆ (val x).support :=
  Finsupp.support_smul.trans (support_mn_left x y)

theorem support_mu_right (x y : Pm K) : (mu x y).support ⊆ (val y).support :=
  Finsupp.support_smul.trans (support_mn_right x y)

theorem isPoint_mu {x y : Pm K} (h : (x, y) ∈ W K) : IsPoint K (mu x y) := by
  have hs : (mu x y).sum (fun _ c => c) = 1 := by
    change tot (mu x y) = 1
    have hsub : (mu x y).support ⊆ (mn x y).support := Finsupp.support_smul
    rw [tot_eq hsub]
    simp only [mu, Finsupp.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← tot_eq subset_rfl]
    exact inv_mul_cancel₀ (dmn_pos h).ne'
  refine ⟨fun j => ?_, hs, K.down_closed (support_val_mem x) (support_mu_left x y)
    (support_nonempty_of_sum hs)⟩
  simp only [mu, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 (dmn_pos h).le) (mn_nonneg x y j)

theorem mu_self (x : Pm K) : mu x x = val x := by
  have h1 : mn x x = val x := by ext j; rw [mn_apply, min_self]
  rw [mu, dmn, h1, tot_val, inv_one, one_smul]

theorem continuous_mu : Continuous fun q : W K => ofFinsupp (mu q.1.1 q.1.2) := by
  have hd : Continuous fun q : W K => dmn q.1.1 q.1.2 :=
    continuous_tot.comp (continuous_mn.comp continuous_subtype_val)
  exact (hd.inv₀ fun q => (dmn_pos q.2).ne').smul (continuous_mn.comp continuous_subtype_val)

/-- The coordinates of `λ(x, y, t)`: `(1 - 2t) x + 2t μ` for `t ≤ 1/2` and
`(2 - 2t) μ + (2t - 1) y` for `t ≥ 1/2`. -/
def lamVal (x y : Pm K) (t : ℝ) : J →₀ ℝ :=
  if t ≤ 1 / 2 then seg (val x) (mu x y) (2 * t) else seg (mu x y) (val y) (2 * t - 1)

theorem isPoint_lamVal {x y : Pm K} (h : (x, y) ∈ W K) (t : I) :
    IsPoint K (lamVal x y t) := by
  have ht0 := t.2.1; have ht1 := t.2.2
  unfold lamVal
  split_ifs with ht
  · exact isPoint_seg x.2 (isPoint_mu h) (support_val_mem x) subset_rfl (support_mu_left x y)
      (by linarith) (by linarith)
  · exact isPoint_seg (isPoint_mu h) y.2 (support_val_mem y) (support_mu_right x y) subset_rfl
      (by linarith) (by linarith)

variable (K) in
/-- **The normalized-minimum interpolation** `λ : W × I → P_m(K)`. -/
def lam : C(W K × I, Pm K) where
  toFun q := ⟨lamVal q.1.1.1 q.1.1.2 q.2, isPoint_lamVal q.1.2 q.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have ht : Continuous fun q : W K × I => (q.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    change Continuous fun q : W K × I => (if (q.2 : ℝ) ≤ 1 / 2 then
      ofFinsupp (seg (val q.1.1.1) (mu q.1.1.1 q.1.1.2) (2 * q.2)) else
      ofFinsupp (seg (mu q.1.1.1 q.1.1.2) (val q.1.1.2) (2 * q.2 - 1)))
    refine Continuous.if_le ?_ ?_ ht continuous_const ?_
    · exact continuous_seg (continuous_valL1.comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_fst))) (continuous_mu.comp continuous_fst)
        (continuous_const.mul ht)
    · exact continuous_seg (continuous_mu.comp continuous_fst) (continuous_valL1.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
        ((continuous_const.mul ht).sub continuous_const)
    · intro q hq
      rw [hq, show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num,
        seg_one, seg_zero]

theorem lam_apply (q : W K × I) : val (lam K q) = lamVal q.1.1.1 q.1.1.2 q.2 := rfl

/-- `λ` starts at the first endpoint. -/
theorem lam_zero (q : W K) : lam K (q, 0) = q.1.1 := Pm.ext' fun j => by
  rw [lam_apply, lamVal]
  split_ifs with h
  · simp [seg_apply]
  · norm_num at h

/-- `λ` ends at the second endpoint. -/
theorem lam_one (q : W K) : lam K (q, 1) = q.1.2 := Pm.ext' fun j => by
  rw [lam_apply, lamVal]
  split_ifs with h
  · norm_num at h
  · simp [seg_apply]
    norm_num

/-- `λ` is constant when the endpoints coincide. -/
theorem lam_diag (q : W K) (hq : q.1.1 = q.1.2) (t : I) : lam K (q, t) = q.1.1 :=
  Pm.ext' fun j => by
    rw [lam_apply, lamVal, ← hq, mu_self]
    split_ifs <;> rw [seg_self]

/-- **Convexity of the open stars**: on `S_j × S_j ⊆ W` the whole interpolation lies in `S_j`. -/
theorem lam_mem_S {j : J} (q : W K) (hq : q.1 ∈ S K j ×ˢ S K j) (t : I) : lam K (q, t) ∈ S K j := by
  have hx : 0 < val q.1.1 j := hq.1
  have hy : 0 < val q.1.2 j := hq.2
  have hmu : 0 < mu q.1.1 q.1.2 j := by
    rw [mu_apply]; exact div_pos (lt_min hx hy) (dmn_pos q.2)
  have ht0 := t.2.1; have ht1 := t.2.2
  show 0 < lamVal q.1.1 q.1.2 t j
  unfold lamVal
  split_ifs with ht
  · exact seg_pos hx hmu (by linarith) (by linarith)
  · exact seg_pos hmu hy (by linarith) (by linarith)

theorem lam_support_subset_left (q : W K) (t : I) (ht : (t : ℝ) ≤ 1 / 2) :
    (val (lam K (q, t))).support ⊆ (val q.1.1).support := by
  rw [lam_apply, lamVal]
  split_ifs with h
  swap; · exact absurd ht h
  exact (support_seg_subset _ _ _).trans (Finset.union_subset subset_rfl (support_mu_left _ _))

theorem lam_support_subset_right (q : W K) (t : I) (ht : 1 / 2 ≤ (t : ℝ)) :
    (val (lam K (q, t))).support ⊆ (val q.1.2).support := by
  rw [lam_apply, lamVal]
  split_ifs with h
  · have : (t : ℝ) = 1 / 2 := le_antisymm h ht
    rw [this, show (2 : ℝ) * (1 / 2) = 1 by norm_num, seg_one]
    exact support_mu_right _ _
  · exact (support_seg_subset _ _ _).trans
      (Finset.union_subset (support_mu_right _ _) subset_rfl)

/-- **Subcomplex preservation**: if both endpoints lie in a subcomplex `L`, so does the whole
interpolation. -/
theorem lam_support_mem (L : SimplicialFiltration.AbstractSimplicialComplex J) (q : W K)
    (hx : (val q.1.1).support ∈ L.faces) (hy : (val q.1.2).support ∈ L.faces) (t : I) :
    (val (lam K (q, t))).support ∈ L.faces := by
  have hne := support_nonempty_of_sum (lam K (q, t)).2.2.1
  rcases le_total (t : ℝ) (1 / 2) with h | h
  · exact L.down_closed hx (lam_support_subset_left q t h) hne
  · exact L.down_closed hy (lam_support_subset_right q t h) hne

end Contraction

end StableAdams.ArithmeticFractureSquare.Realization
