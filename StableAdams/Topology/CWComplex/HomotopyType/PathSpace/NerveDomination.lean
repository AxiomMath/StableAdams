module

public import StableAdams.AlgebraicTopology.SimplicialComplex.Realization.MetricComparison
public import Mathlib.Topology.PartitionOfUnity
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.EMetricSpace.Paracompact
import StableAdams.Topology.MetricSpace.PointStarRefinement
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Nerve domination of a locally contractible metric space

Let `T` be a metric space with a diagonal neighbourhood `W ⊆ T × T`, a continuous interpolation
`λ : W × I → T` from the first to the second endpoint, and an open cover by `λ`-convex sets
`V b`. Then `T` is dominated by the weak realization `P_w(N)` of a simplicial complex `N`
(a Hausdorff CW complex, `cwComplex`): there are continuous `a : T → P_w(N)` and
`q : P_w(N) → T` with `q ∘ a ≃ id`.

* `NerveDom.nerve U`: the nerve of a family of sets.
* `NerveDom.aMap ρ`: the barycentric map of a partition of unity `ρ` subordinate to `U`.
* `NerveDom.qPt`: for a linear order on the vertices and vertex images `w`, the point
  `Σ x_j j` with least support vertex `j` goes to `λ(w_j, q(x'), 1 - x_j)`, `x'` the
  renormalized rest; `NerveDom.qPt_cone` is the cone formula on a face, and
  `NerveDom.continuous_qPt` its continuity on `P_w(K)` when the vertex images of every face lie
  in one `λ`-convex set.
-/

open Set Topology Function Metric

open scoped unitInterval

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.Realization

namespace NerveDom

/-! ### The interpolation extended off `W` -/

section Interp

variable {T : Type u} [TopologicalSpace T] (Wd : Set (T × T)) (lam : C(Wd × I, T))

open Classical in
/-- `λ` extended by the first endpoint off `W`. -/
def lamE (x y : T) (t : I) : T := if h : (x, y) ∈ Wd then lam (⟨(x, y), h⟩, t) else x

theorem lamE_of_mem {x y : T} (h : (x, y) ∈ Wd) (t : I) :
    lamE Wd lam x y t = lam (⟨(x, y), h⟩, t) := dite_eq_left h

theorem lamE_zero (h0 : ∀ p : Wd, lam (p, 0) = p.1.1) (x y : T) : lamE Wd lam x y 0 = x := by
  unfold lamE
  split_ifs with h
  · exact h0 _
  · rfl

theorem lamE_one (h1 : ∀ p : Wd, lam (p, 1) = p.1.2) {x y : T} (h : (x, y) ∈ Wd) :
    lamE Wd lam x y 1 = y := by
  rw [lamE_of_mem Wd lam h]; exact h1 _

/-- A `λ`-convex set: `S × S ⊆ W` and `λ(S × S × I) ⊆ S`. -/
def IsConv (S : Set T) : Prop := S ×ˢ S ⊆ Wd ∧ ∀ p : Wd, p.1 ∈ S ×ˢ S → ∀ t, lam (p, t) ∈ S

theorem lamE_mem {S : Set T} (hS : IsConv Wd lam S) {x y : T} (hx : x ∈ S) (hy : y ∈ S)
    (t : I) : lamE Wd lam x y t ∈ S := by
  rw [lamE_of_mem Wd lam (hS.1 ⟨hx, hy⟩)]; exact hS.2 _ ⟨hx, hy⟩ t

end Interp

/-! ### Probability vectors -/

section Prob

variable {α : Type v}

/-- Nonnegative finitely supported weights of total mass one. -/
def IsProb (x : α →₀ ℝ) : Prop := (∀ j, 0 ≤ x j) ∧ tot x = 1

theorem IsProb.support_nonempty {x : α →₀ ℝ} (hx : IsProb x) : x.support.Nonempty :=
  support_nonempty_of_sum hx.2

theorem IsProb.pos {x : α →₀ ℝ} (hx : IsProb x) {j : α} (hj : j ∈ x.support) : 0 < x j :=
  lt_of_le_of_ne (hx.1 j) (Ne.symm (Finsupp.mem_support_iff.1 hj))

theorem IsProb.le_one {x : α →₀ ℝ} (hx : IsProb x) (j : α) : x j ≤ 1 := by
  classical
  have h := Finset.single_le_sum (f := fun i => x i) (fun i _ => hx.1 i)
    (Finset.mem_insert_self j x.support)
  rw [← tot_eq (Finset.subset_insert j x.support), hx.2] at h
  exact h

theorem IsProb.lt_one {x : α →₀ ℝ} (hx : IsProb x) {j : α} (hj : j ∈ x.support)
    (hne : x.support ≠ {j}) : x j < 1 := by
  classical
  obtain ⟨i, hi, hij⟩ : ∃ i ∈ x.support, i ≠ j := by
    by_contra hcon
    push Not at hcon
    exact hne (Finset.eq_singleton_iff_unique_mem.2 ⟨hj, hcon⟩)
  have hsub : ({i, j} : Finset α) ⊆ x.support :=
    Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj)
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => x k) hsub (fun k _ _ => hx.1 k)
  rw [Finset.sum_pair hij, ← tot_eq subset_rfl, hx.2] at h
  linarith [hx.pos hi]

theorem IsProb.eq_single {x : α →₀ ℝ} (hx : IsProb x) {j : α} (hj : x j = 1) :
    x = Finsupp.single j 1 := by
  ext i
  by_cases hij : i = j
  · subst hij; rw [Finsupp.single_eq_same, hj]
  · rw [Finsupp.single_eq_of_ne hij]
    by_contra hne
    have hi : i ∈ x.support := Finsupp.mem_support_iff.2 hne
    have hjs : j ∈ x.support := Finsupp.mem_support_iff.2 (by rw [hj]; exact one_ne_zero)
    have hns : x.support ≠ {j} := fun h => hij (Finset.mem_singleton.1 (h ▸ hi))
    linarith [hx.lt_one hjs hns]

theorem isProb_single (j : α) : IsProb (Finsupp.single j (1 : ℝ)) := by
  classical
  refine ⟨fun i => ?_, ?_⟩
  · rw [Finsupp.single_apply]; split_ifs <;> norm_num
  · rw [tot_eq Finsupp.support_single_subset, Finset.sum_singleton, Finsupp.single_eq_same]

theorem isProb_ext {F : Finset α} (y : stdSimplex ℝ F) : IsProb (ext F y.1) := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [ext_apply]; split_ifs
    exacts [y.2.1 _, le_rfl]
  · show (ext F y.1).sum (fun _ a => a) = 1
    rw [ext_sum _ _ _ (fun _ => rfl)]; exact y.2.2

theorem IsProb.seg {a b : α →₀ ℝ} (ha : IsProb a) (hb : IsProb b) (t : I) :
    IsProb (seg a b t) := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [seg_apply]
    exact add_nonneg (mul_nonneg (by linarith [t.2.2]) (ha.1 j)) (mul_nonneg t.2.1 (hb.1 j))
  · rw [tot_seg, ha.2, hb.2]; ring

/-- Remove the vertex `j` and renormalize. -/
def rest (x : α →₀ ℝ) (j : α) : α →₀ ℝ := (1 - x j)⁻¹ • x.erase j

theorem rest_apply [DecidableEq α] (x : α →₀ ℝ) (j i : α) :
    rest x j i = (1 - x j)⁻¹ * (if i = j then 0 else x i) := by
  rw [rest, Finsupp.smul_apply, Finsupp.erase_apply, smul_eq_mul]

theorem support_rest [DecidableEq α] {x : α →₀ ℝ} {j : α} (hj : x j < 1) :
    (rest x j).support = x.support.erase j := by
  have : (1 - x j)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  rw [rest, Finsupp.support_smul_eq this, Finsupp.support_erase]

theorem IsProb.isProb_rest {x : α →₀ ℝ} (hx : IsProb x) {j : α} (hj : x j < 1) :
    IsProb (rest x j) := by
  classical
  have hpos : 0 < 1 - x j := by linarith
  refine ⟨fun i => ?_, ?_⟩
  · rw [rest_apply]; split_ifs
    · simp
    · exact mul_nonneg (inv_nonneg.2 hpos.le) (hx.1 i)
  · set s := insert j x.support
    have hjs : j ∈ s := Finset.mem_insert_self j _
    have hsub : (rest x j).support ⊆ s :=
      (support_rest hj).trans_subset ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _))
    rw [tot_eq hsub]
    simp only [rest_apply]
    rw [← Finset.mul_sum]
    have e1 := Finset.add_sum_erase s (fun i => if i = j then (0 : ℝ) else x i) hjs
    have e2 := Finset.add_sum_erase s (fun i => x i) hjs
    have e3 : ∑ i ∈ s.erase j, (if i = j then (0 : ℝ) else x i) = ∑ i ∈ s.erase j, x i :=
      Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
    have e4 : ∑ i ∈ s, x i = 1 := by rw [← tot_eq (Finset.subset_insert j x.support), hx.2]
    beta_reduce at e1
    have e5 : (if j = j then (0 : ℝ) else x j) = 0 := ite_eq_left rfl
    rw [e5, zero_add, e3] at e1
    rw [← e1]
    have : ∑ i ∈ s.erase j, x i = 1 - x j := by linarith
    rw [this]; field_simp

theorem seg_rest (x : α →₀ ℝ) {j : α} (hj : x j < 1) :
    StableAdams.ArithmeticFractureSquare.Realization.seg (Finsupp.single j 1) (rest x j) (1 - x j) = x := by
  classical
  have hpos : (1 - x j) ≠ 0 := by linarith
  ext i
  rw [seg_apply, rest_apply]
  by_cases hij : i = j
  · subst hij; rw [Finsupp.single_eq_same, ite_eq_left rfl]; ring
  · rw [Finsupp.single_eq_of_ne hij, ite_eq_right hij]; field_simp; ring

theorem support_seg_single_subset [LinearOrder α] {F : Finset α} (hF : F.Nonempty)
    {y : α →₀ ℝ} (hyF : y.support ⊆ F.erase (F.min' hF)) (t : ℝ) :
    (seg (Finsupp.single (F.min' hF) 1) y t).support ⊆ F := fun i hi => by
  by_contra hiF
  have h1 : i ≠ F.min' hF := fun e => hiF (e ▸ Finset.min'_mem F hF)
  have h2 : y i = 0 :=
    Finsupp.notMem_support_iff.1 (fun h => hiF (Finset.mem_of_mem_erase (hyF h)))
  exact Finsupp.mem_support_iff.1 hi (by rw [seg_apply, Finsupp.single_eq_of_ne h1, h2]; ring)

end Prob

/-! ### The ordered interpolation map on points -/

section Q

variable {T : Type u} [TopologicalSpace T] (Wd : Set (T × T)) (lam : C(Wd × I, T))
  {α : Type v} [LinearOrder α] (w : α → T) (x0 : T)

/-- Fuelled recursion: least support vertex `j`, then `λ(w_j, q(rest), 1 - x_j)`. -/
def qAux : ℕ → (α →₀ ℝ) → T
  | 0, _ => x0
  | n + 1, x =>
    if h : x.support.Nonempty then
      if x.support.card = 1 then w (x.support.min' h)
      else lamE Wd lam (w (x.support.min' h)) (qAux n (rest x (x.support.min' h)))
        (projIcc (0 : ℝ) 1 zero_le_one (1 - x (x.support.min' h)))
    else x0

/-- The map `q` on points: fuel equal to the support size. -/
def qPt (x : α →₀ ℝ) : T := qAux Wd lam w x0 x.support.card x

theorem qPt_single {x : α →₀ ℝ} {j : α} (h : x.support = {j}) : qPt Wd lam w x0 x = w j := by
  have hne : x.support.Nonempty := h ▸ Finset.singleton_nonempty j
  have hmin : x.support.min' hne = j :=
    Finset.mem_singleton.1 (h.subst (motive := fun s => x.support.min' hne ∈ s)
      (Finset.min'_mem x.support hne))
  have hc : x.support.card = 1 := by rw [h, Finset.card_singleton]
  unfold qPt
  rw [hc, qAux, dite_eq_left hne, ite_eq_left hc, hmin]

theorem qPt_unfold {x : α →₀ ℝ} (hx : IsProb x) (hne : x.support.Nonempty)
    (hns : x.support ≠ {x.support.min' hne}) :
    qPt Wd lam w x0 x = lamE Wd lam (w (x.support.min' hne))
      (qPt Wd lam w x0 (rest x (x.support.min' hne)))
      (projIcc (0 : ℝ) 1 zero_le_one (1 - x (x.support.min' hne))) := by
  have hjm : x.support.min' hne ∈ x.support := Finset.min'_mem _ _
  have hlt := hx.lt_one hjm hns
  have hcard : (rest x (x.support.min' hne)).support.card + 1 = x.support.card := by
    rw [support_rest hlt, Finset.card_erase_add_one hjm]
  have hc1 : x.support.card ≠ 1 := by
    intro h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    have := ha.subst (motive := fun s => x.support.min' hne ∈ s) hjm
    exact hns (ha.trans (by rw [Finset.mem_singleton.1 this]))
  unfold qPt
  rw [← hcard, qAux, dite_eq_left hne, ite_eq_right hc1]

theorem qPt_mem {S : Set T} (hS : IsConv Wd lam S) :
    ∀ (n : ℕ) (x : α →₀ ℝ), x.support.card = n → IsProb x → (∀ i ∈ x.support, w i ∈ S) →
      qPt Wd lam w x0 x ∈ S := by
  intro n
  induction n with
  | zero =>
    intro x hc hx _
    exact absurd hc (Finset.card_ne_zero.2 hx.support_nonempty)
  | succ n ih =>
    intro x hc hx hw
    have hne := hx.support_nonempty
    have hjm := Finset.min'_mem x.support hne
    by_cases hs : x.support = {x.support.min' hne}
    · rw [qPt_single Wd lam w x0 hs]; exact hw _ hjm
    · have hlt := hx.lt_one hjm hs
      rw [qPt_unfold Wd lam w x0 hx hne hs]
      refine lamE_mem Wd lam hS (hw _ hjm) (ih _ ?_ (hx.isProb_rest hlt) ?_) _
      · rw [support_rest hlt, Finset.card_erase_of_mem hjm, hc]; rfl
      · intro i hi
        rw [support_rest hlt] at hi
        exact hw i (Finset.mem_of_mem_erase hi)

theorem qPt_mem' {S : Set T} (hS : IsConv Wd lam S) {x : α →₀ ℝ} (hx : IsProb x)
    (hw : ∀ i ∈ x.support, w i ∈ S) : qPt Wd lam w x0 x ∈ S :=
  qPt_mem Wd lam w x0 hS _ x rfl hx hw

/-- **Cone formula.** On the simplex of `F` with least vertex `j`, the point
`(1 - t) j + t y` (`y` on the opposite face) goes to `λ(w_j, q(y), t)`. -/
theorem qPt_cone (h0 : ∀ p : Wd, lam (p, 0) = p.1.1) (h1 : ∀ p : Wd, lam (p, 1) = p.1.2)
    {S : Set T} (hS : IsConv Wd lam S) {F : Finset α} (hF : F.Nonempty)
    (hFS : ∀ i ∈ F, w i ∈ S) {y : α →₀ ℝ} (hy : IsProb y)
    (hyF : y.support ⊆ F.erase (F.min' hF)) (t : I) :
    qPt Wd lam w x0 (seg (Finsupp.single (F.min' hF) 1) y t) =
      lamE Wd lam (w (F.min' hF)) (qPt Wd lam w x0 y) t := by
  have hjF := Finset.min'_mem F hF
  have hyj : y (F.min' hF) = 0 :=
    Finsupp.notMem_support_iff.1 (fun h => Finset.notMem_erase _ F (hyF h))
  have hqy : qPt Wd lam w x0 y ∈ S :=
    qPt_mem' Wd lam w x0 hS hy (fun i hi => hFS i (Finset.mem_of_mem_erase (hyF hi)))
  rcases eq_or_ne (t : ℝ) 0 with ht0 | ht0
  · have : t = 0 := Subtype.ext ht0
    subst this
    rw [lamE_zero Wd lam h0, Set.Icc.coe_zero, seg_zero]
    exact qPt_single Wd lam w x0 (Finsupp.support_single _ one_ne_zero)
  rcases eq_or_ne (t : ℝ) 1 with ht1 | ht1
  · have : t = 1 := Subtype.ext ht1
    subst this
    rw [Set.Icc.coe_one, seg_one]
    exact (lamE_one Wd lam h1 (hS.1 ⟨hFS _ hjF, hqy⟩)).symm
  have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
  have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
  set j := F.min' hF with hjdef
  set x := seg (Finsupp.single j 1) y t with hxdef
  have hxj : x j = 1 - t := by rw [hxdef, seg_apply, Finsupp.single_eq_same, hyj]; ring
  have hxi : ∀ i, i ≠ j → x i = t * y i := fun i hi => by
    rw [hxdef, seg_apply, Finsupp.single_eq_of_ne hi]; ring
  have hx : IsProb x := (isProb_single j).seg hy t
  have hjx : j ∈ x.support := Finsupp.mem_support_iff.2 (by rw [hxj]; exact ne_of_gt (by linarith))
  have hxF : x.support ⊆ F := support_seg_single_subset hF hyF t
  have hne : x.support.Nonempty := ⟨j, hjx⟩
  have hmin : x.support.min' hne = j :=
    le_antisymm (Finset.min'_le _ _ hjx) (Finset.min'_le F _ (hxF (Finset.min'_mem _ _)))
  have hns : x.support ≠ {x.support.min' hne} := by
    rw [hmin]
    intro h
    obtain ⟨i, hi⟩ := hy.support_nonempty
    have hij : i ≠ j := fun e => Finset.notMem_erase j F (e ▸ hyF hi)
    have : i ∈ x.support := Finsupp.mem_support_iff.2 (by
      rw [hxi i hij]; exact mul_ne_zero ht0 (Finsupp.mem_support_iff.1 hi))
    rw [h] at this
    exact hij (Finset.mem_singleton.1 this)
  have hrest : rest x j = y := by
    ext i
    rw [rest_apply, hxj]
    split_ifs with hij
    · rw [hij, hyj]; simp
    · rw [hxi i hij, sub_sub_cancel]; field_simp
  rw [qPt_unfold Wd lam w x0 hx hne hns, hmin, hrest, hxj, sub_sub_cancel, Set.projIcc_val]

end Q

/-! ### The cone map of a simplex -/

section Cone

variable {α : Type v} [LinearOrder α]

/-- The cone map `Δ^{F - j} × I → Δ^F`, `(y, t) ↦ (1 - t) j + t y`, `j` the least vertex. -/
def cone {F : Finset α} (hF : F.Nonempty) (p : stdSimplex ℝ (F.erase (F.min' hF)) × I) :
    stdSimplex ℝ F :=
  toSimplex (seg (Finsupp.single (F.min' hF) 1) (ext (F.erase (F.min' hF)) p.1.1) p.2)
    ((isProb_single _).seg (isProb_ext p.1) p.2).1
    ((isProb_single _).seg (isProb_ext p.1) p.2).2
    (support_seg_single_subset hF (support_ext_subset _ _) _)

theorem ext_cone {F : Finset α} (hF : F.Nonempty) (p : stdSimplex ℝ (F.erase (F.min' hF)) × I) :
    ext F (cone hF p).1 = seg (Finsupp.single (F.min' hF) 1) (ext (F.erase (F.min' hF)) p.1.1) p.2 :=
  ext_toSimplex _ _ _ _

theorem continuous_cone {F : Finset α} (hF : F.Nonempty) : Continuous (cone hF) := by
  unfold cone toSimplex
  refine Continuous.subtype_mk (continuous_pi fun i : F => ?_) _
  simp only [seg_apply]
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
    continuous_const).add ((continuous_subtype_val.comp continuous_snd).mul
    ((continuous_ext_apply _ (i : α)).comp (continuous_subtype_val.comp continuous_fst)))

omit [LinearOrder α] in
theorem simplex_ext_inj {F : Finset α} {y z : stdSimplex ℝ F} (h : ext F y.1 = ext F z.1) :
    y = z :=
  Subtype.ext (funext fun i => by rw [← ext_apply_mem F y.1 i, ← ext_apply_mem F z.1 i, h])

theorem surjective_cone {F : Finset α} (hF : F.Nonempty)
    (hF' : (F.erase (F.min' hF)).Nonempty) : Surjective (cone hF) := by
  intro z
  have hx : IsProb (ext F z.1) := isProb_ext z
  rcases (hx.le_one (F.min' hF)).lt_or_eq with hlt | heq
  · have hy := hx.isProb_rest hlt
    have hsub : (rest (ext F z.1) (F.min' hF)).support ⊆ F.erase (F.min' hF) := by
      rw [support_rest hlt]
      exact Finset.erase_subset_erase (F.min' hF) (support_ext_subset F z.1)
    refine ⟨(toSimplex (rest (ext F z.1) (F.min' hF)) hy.1 hy.2 hsub,
      ⟨1 - ext F z.1 (F.min' hF), by linarith [hx.1 (F.min' hF)], by
        linarith [hx.1 (F.min' hF)]⟩), simplex_ext_inj ?_⟩
    rw [ext_cone]
    dsimp only
    refine (congrArg (fun v => seg (Finsupp.single (F.min' hF) 1) v
      (1 - ext F z.1 (F.min' hF))) (ext_toSimplex _ _ _ _)).trans ?_
    exact seg_rest (ext F z.1) hlt
  · obtain ⟨i, hi⟩ := hF'
    have hv := isProb_single (α := α) i
    refine ⟨(toSimplex (Finsupp.single i 1) hv.1 hv.2
      (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hi)), 0),
      simplex_ext_inj ?_⟩
    rw [ext_cone]
    simp only [Set.Icc.coe_zero, seg_zero]
    exact (hx.eq_single heq).symm

theorem isQuotientMap_cone {F : Finset α} (hF : F.Nonempty)
    (hF' : (F.erase (F.min' hF)).Nonempty) : IsQuotientMap (cone hF) :=
  (continuous_cone hF).isClosedMap.isQuotientMap (continuous_cone hF) (surjective_cone hF hF')

end Cone

/-! ### Continuity of `q` on the weak realization -/

section QCont

variable {T : Type u} [TopologicalSpace T] (Wd : Set (T × T)) (lam : C(Wd × I, T))
  {α : Type v} [LinearOrder α] (w : α → T) (x0 : T)

theorem continuous_qPt_face (h0 : ∀ p : Wd, lam (p, 0) = p.1.1)
    (h1 : ∀ p : Wd, lam (p, 1) = p.1.2) (K : SimplicialFiltration.AbstractSimplicialComplex α)
    (hK : ∀ F ∈ K.faces, ∃ S, IsConv Wd lam S ∧ ∀ i ∈ F, w i ∈ S) :
    ∀ (n : ℕ) (F : Finset α), F ∈ K.faces → F.card = n + 1 →
      Continuous fun y : stdSimplex ℝ F => qPt Wd lam w x0 (ext F y.1) := by
  intro n
  induction n with
  | zero =>
    intro F _ hc
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hc
    refine continuous_of_const fun y y' => ?_
    have hs : ∀ y : stdSimplex ℝ ({j} : Finset α), (ext {j} y.1).support = {j} := fun y =>
      (Finset.subset_singleton_iff.1 (support_ext_subset _ _)).resolve_left
        (isProb_ext y).support_nonempty.ne_empty
    rw [qPt_single Wd lam w x0 (hs y), qPt_single Wd lam w x0 (hs y')]
  | succ n ih =>
    intro F hFK hc
    have hF : F.Nonempty := K.nonempty_of_mem hFK
    have hjF := Finset.min'_mem F hF
    have hc' : (F.erase (F.min' hF)).card = n + 1 := by
      rw [Finset.card_erase_of_mem hjF, hc]; rfl
    have hF' : (F.erase (F.min' hF)).Nonempty := Finset.card_pos.1 (by omega)
    have hF'K : F.erase (F.min' hF) ∈ K.faces := K.down_closed hFK (Finset.erase_subset _ _) hF'
    have hg := ih _ hF'K hc'
    obtain ⟨S, hS, hFS⟩ := hK F hFK
    have hmem : ∀ y : stdSimplex ℝ (F.erase (F.min' hF)),
        (w (F.min' hF), qPt Wd lam w x0 (ext (F.erase (F.min' hF)) y.1)) ∈ Wd := fun y =>
      hS.1 ⟨hFS _ hjF, qPt_mem' Wd lam w x0 hS (isProb_ext y)
        (fun i hi => hFS i (Finset.mem_of_mem_erase (support_ext_subset _ _ hi)))⟩
    refine (isQuotientMap_cone hF hF').continuous_iff.2 ?_
    have heq : ((fun y : stdSimplex ℝ F => qPt Wd lam w x0 (ext F y.1)) ∘ cone hF) =
        fun p : stdSimplex ℝ (F.erase (F.min' hF)) × I =>
          lam ((⟨(w (F.min' hF), qPt Wd lam w x0 (ext (F.erase (F.min' hF)) p.1.1)), hmem p.1⟩ :
            Wd), p.2) := by
      funext p
      simp only [comp_apply, ext_cone]
      rw [qPt_cone Wd lam w x0 h0 h1 hS hF hFS (isProb_ext p.1) (support_ext_subset _ _),
        lamE_of_mem Wd lam (hmem p.1)]
    rw [heq]
    have hc1 : Continuous fun p : stdSimplex ℝ (F.erase (F.min' hF)) × I =>
        ((⟨(w (F.min' hF), qPt Wd lam w x0 (ext (F.erase (F.min' hF)) p.1.1)), hmem p.1⟩ :
          Wd)) :=
      Continuous.subtype_mk (continuous_const.prodMk (hg.comp continuous_fst)) _
    exact lam.continuous.comp (hc1.prodMk continuous_snd)

/-- **`q` is continuous on `P_w(K)`** when the vertex images of every face lie in one
`λ`-convex set. -/
theorem continuous_qPt (h0 : ∀ p : Wd, lam (p, 0) = p.1.1)
    (h1 : ∀ p : Wd, lam (p, 1) = p.1.2) (K : SimplicialFiltration.AbstractSimplicialComplex α)
    (hK : ∀ F ∈ K.faces, ∃ S, IsConv Wd lam S ∧ ∀ i ∈ F, w i ∈ S) :
    Continuous fun x : Pw K => qPt Wd lam w x0 x.1 := by
  refine continuous_of_face fun F hF => ?_
  have hpos : 0 < F.card := Finset.card_pos.2 (K.nonempty_of_mem hF)
  exact continuous_qPt_face Wd lam w x0 h0 h1 K hK (F.card - 1) F hF (by omega)

end QCont

/-! ### The nerve and the barycentric map of a partition of unity -/

section Nerve

variable {T : Type u} [TopologicalSpace T] {α : Type v} (U : α → Set T)

/-- The nerve of a family of sets: the finite nonempty subfamilies with a common point. -/
def nerve : SimplicialFiltration.AbstractSimplicialComplex α where
  faces := {F | F.Nonempty ∧ ∃ x, ∀ i ∈ F, x ∈ U i}
  nonempty_of_mem := fun _ h => h.1
  down_closed := fun _ _ hs hts ht =>
    ⟨ht, let ⟨x, hx⟩ := hs.2; ⟨x, fun i hi => hx i (hts hi)⟩⟩

variable {U} (ρ : PartitionOfUnity α T)

/-- The barycentric coordinates `x ↦ (ρ_j(x))_j`. -/
def aVal (x : T) : α →₀ ℝ :=
  Finsupp.ofSupportFinite (fun i => ρ i x) (ρ.locallyFinite.point_finite x)

theorem aVal_apply (x : T) (i : α) : aVal ρ x i = ρ i x := rfl

theorem support_aVal_subset (x : T) : (aVal ρ x).support ⊆ ρ.finsupport x := fun _ hi =>
  (ρ.mem_finsupport x).2 (Finsupp.mem_support_iff.1 hi)

theorem mem_of_mem_support_aVal (hρ : ρ.IsSubordinate U) {x : T} {i : α}
    (hi : i ∈ (aVal ρ x).support) : x ∈ U i :=
  hρ i (subset_tsupport _ (Finsupp.mem_support_iff.1 hi))

theorem isPoint_aVal (hρ : ρ.IsSubordinate U) (x : T) : IsPoint (nerve U) (aVal ρ x) := by
  have hsum : (aVal ρ x).sum (fun _ a => a) = 1 := by
    rw [Finsupp.sum_of_support_subset _ (support_aVal_subset ρ x) _ (fun _ _ => rfl)]
    exact ρ.sum_finsupport (mem_univ x)
  exact ⟨fun i => ρ.nonneg i x, hsum, support_nonempty_of_sum hsum, x,
    fun i hi => mem_of_mem_support_aVal ρ hρ hi⟩

/-- The barycentric map `a : T → P_w(N(U))`. -/
def aFun (hρ : ρ.IsSubordinate U) (x : T) : Pw (nerve U) := ⟨aVal ρ x, isPoint_aVal ρ hρ x⟩

theorem continuous_aFun (hρ : ρ.IsSubordinate U) : Continuous (aFun ρ hρ) := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  set G := ρ.fintsupport x0
  have hG : G ∈ (nerve U).faces := by
    refine ⟨?_, x0, fun i hi => hρ i ((ρ.mem_fintsupport_iff x0 i).1 hi)⟩
    obtain ⟨i, hi⟩ := (isPoint_aVal ρ hρ x0).2.2.1
    exact ⟨i, ρ.finsupport_subset_fintsupport x0 (support_aVal_subset ρ x0 hi)⟩
  obtain ⟨O, hOsub, hOopen, hx0⟩ := mem_nhds_iff.1 (ρ.eventually_finsupport_subset x0)
  have hcont : ContinuousOn (aFun ρ hρ) O := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_into_face hG (fun y => (support_aVal_subset ρ y.1).trans (hOsub y.2))
      (fun i _ => ?_)
    exact (ρ i).continuous.comp continuous_subtype_val
  exact hcont.continuousAt (hOopen.mem_nhds hx0)

end Nerve

end NerveDom

open NerveDom in
/-- Let `T` be a metric space with an open
diagonal neighbourhood `W ⊆ T × T`, a continuous interpolation `λ : W × I → T` from the first
endpoint to the second with `λ(x, x, t) = x`, and an open cover by `λ`-convex sets `V b`
(`V b × V b ⊆ W` and `λ(V b × V b × I) ⊆ V b`). Then there are a simplicial complex `K` on a
vertex type in the universe of `T` — its weak realization `Pw K` is a Hausdorff CW complex
(`cwComplex K`, `T2Space`) — and continuous maps `a : T → Pw K`, `q : Pw K → T` with a
homotopy `q ∘ a ≃ id_T`. No connectedness or cardinality hypothesis on `T`. (The openness of
`W` and the diagonal condition are part of the statement but not needed by the proof.) -/
theorem nerve_domination {T : Type u} [MetricSpace T] {β : Type v} (W : Set (T × T))
    (_hW : IsOpen W) (lam : C(W × I, T)) (h0 : ∀ p : W, lam (p, 0) = p.1.1)
    (h1 : ∀ p : W, lam (p, 1) = p.1.2) (_hdiag : ∀ p : W, p.1.1 = p.1.2 → ∀ t, lam (p, t) = p.1.1)
    (V : β → Set T) (hVopen : ∀ b, IsOpen (V b)) (hVcover : ⋃ b, V b = univ)
    (hVconv : ∀ b, V b ×ˢ V b ⊆ W ∧ ∀ p : W, p.1 ∈ V b ×ˢ V b → ∀ t, lam (p, t) ∈ V b) :
    ∃ (J : Type u) (K : SimplicialFiltration.AbstractSimplicialComplex J) (a : C(T, Pw K))
      (q : C(Pw K, T)),
      Nonempty (ContinuousMap.Homotopy (q.comp a) (ContinuousMap.id T)) := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨x0⟩⟩
  · let K : SimplicialFiltration.AbstractSimplicialComplex PEmpty.{u + 1} :=
      ⟨∅, fun _ h => h.elim, fun _ _ h => h.elim⟩
    have : IsEmpty (Pw K) := isEmpty_of_faces_eq_empty rfl
    refine ⟨PEmpty, K, ⟨fun x => isEmptyElim x, continuous_of_const fun x => isEmptyElim x⟩,
      ⟨fun x => isEmptyElim x, continuous_of_const fun x => isEmptyElim x⟩, ⟨?_⟩⟩
    exact { toFun := fun p => isEmptyElim p.2
            continuous_toFun := continuous_of_const fun p => isEmptyElim p.2
            map_zero_left := fun x => isEmptyElim x
            map_one_left := fun x => isEmptyElim x }
  obtain ⟨α, U, hUo, hUne, _, hUc, hstar⟩ :=
    StableAdams.ArithmeticFractureSquare.exists_locallyFinite_pointStar_refinement V hVopen hVcover
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hUo (by rw [hUc])
  let _ : LinearOrder α := @linearOrderOfSTO α WellOrderingRel _ (Classical.decRel _)
  choose wv hwv using hUne
  have hstarmem : ∀ z i, z ∈ U i → wv i ∈ ⋃ (a) (_ : z ∈ U a), U a := fun z i hz =>
    mem_iUnion₂.2 ⟨i, hz, hwv i⟩
  have hK : ∀ F ∈ (nerve U).faces, ∃ S, IsConv W lam S ∧ ∀ i ∈ F, wv i ∈ S := by
    rintro F ⟨_, z, hz⟩
    obtain ⟨b, hb⟩ := hstar z
    exact ⟨V b, hVconv b, fun i hi => hb (hstarmem z i (hz i hi))⟩
  let q : C(Pw (nerve U), T) :=
    ⟨fun x => qPt W lam wv x0 x.1, continuous_qPt W lam wv x0 h0 h1 _ hK⟩
  let a : C(T, Pw (nerve U)) := ⟨aFun ρ hρ, continuous_aFun ρ hρ⟩
  have hmem : ∀ x : T, (q (a x), x) ∈ W := by
    intro x
    obtain ⟨b, hb⟩ := hstar x
    have hqa : q (a x) ∈ V b :=
      qPt_mem' W lam wv x0 (hVconv b) ⟨(a x).2.1, (a x).2.2.1⟩
        (fun i hi => hb (hstarmem x i (mem_of_mem_support_aVal ρ hρ hi)))
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hUc ▸ mem_univ x)
    exact (hVconv b).1 ⟨hqa, hb (mem_iUnion₂.2 ⟨i, hi, hi⟩)⟩
  refine ⟨α, nerve U, a, q, ⟨?_⟩⟩
  exact
    { toFun := fun p => lam (⟨(q (a p.2), p.2), hmem p.2⟩, p.1)
      continuous_toFun := lam.continuous.comp (Continuous.prodMk (Continuous.subtype_mk
        ((q.continuous.comp (a.continuous.comp continuous_snd)).prodMk continuous_snd) _)
        continuous_fst)
      map_zero_left := fun x => h0 _
      map_one_left := fun x => h1 _ }

end StableAdams.ArithmeticFractureSquare.Realization
