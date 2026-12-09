module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.DegreewiseSmash
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.ThresholdLabel
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.CountingFunction
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reduction of generators of `Q(⋀ⱼ C(fⱼ))`

* `exists_face`: every simplex point is the image under a face of a point with all coordinates
  positive (remove the zero-weight vertices);
* `collapse x`: the degeneracy determined by the thresholds of the interval coordinates
  (`thrSet`); with positive weights and no basepoint coordinate it produces a *reduced* generator
  (`isReduced_collapse`; `IsReduced`: no basepoint coordinate, positive weights, every positive
  vertex a threshold).
-/

noncomputable section

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

/-! ### Faces onto the support -/

theorem exists_face (s : SimplexCategory) (t : Δ.{u} s) :
    ∃ (s' : SimplexCategory) (δ : s' ⟶ s) (t' : Δ.{u} s'),
      simplexMap δ t' = t ∧ ∀ v, 0 < coord t' v := by
  classical
  set S := Finset.univ.filter fun i => 0 < coord t i
  have hzero : ∀ i, i ∉ S → coord t i = 0 := fun i hi =>
    le_antisymm (by simpa [S] using hi) (coord_nonneg t i)
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sum_coord t
    rw [Finset.sum_eq_zero fun i _ => hzero i (by rw [h]; simp)] at h1
    exact zero_ne_one h1
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 hS)
  let e := S.orderEmbOfFin hm
  have heS : ∀ v, e v ∈ S := fun v => S.orderEmbOfFin_mem hm v
  have himg : Finset.univ.image e = S := by
    simp [e, Finset.image_orderEmbOfFin_univ]
  have hsum : ∑ v, coord t (e v) = 1 := by
    rw [← Finset.sum_image (fun v _ w _ h => e.injective h), himg]
    rw [← sum_coord t]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi
  let δ : SimplexCategory.mk m ⟶ s := SimplexCategory.mkHom e.toOrderHom
  let t' : Δ.{u} (SimplexCategory.mk m) :=
    (SimplexCategory.toTopSet _).symm ⟨fun v => coord t (e v), fun v => coord_nonneg t _, hsum⟩
  refine ⟨SimplexCategory.mk m, δ, t', ?_, fun v => ?_⟩
  · apply Δ_ext
    intro i
    rw [coord_simplexMap]
    by_cases hi : i ∈ S
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (himg ▸ hi)
      rw [Finset.sum_eq_single_of_mem (s := Finset.univ.filter fun w => δ w = e v) v
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
        fun w hw hwv => by
          have h := (Finset.mem_filter.1 hw).2
          first | exact absurd (e.injective h) hwv | exact absurd h.symm hwv | exact absurd h hwv]
      rfl
    · rw [hzero i hi, Finset.sum_eq_zero]
      intro v hv
      exact absurd ((show e v = i from (Finset.mem_filter.1 hv).2) ▸ heS v) hi
  · change 0 < coord t (e v)
    simpa [S] using heS v

/-! ### Reduced generators -/

variable {ι : Type} {U A : ι → Type u} [∀ j, TopologicalSpace (U j)]
  [∀ j, TopologicalSpace (A j)] (f : ∀ j, C(U j, A j))

/-- Reduced generator data: no basepoint coordinate, positive weights, and every positive vertex is
the threshold of some interval coordinate. -/
structure IsReduced {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s) (t : Δ.{u} s) : Prop where
  noBase : ∀ j, x j ≠ Sum.inl ()
  pos : ∀ i, 0 < coord t i
  jumps : ∀ v : Fin (s.len + 1), v ≠ 0 → ∃ j a u, x j = Sum.inr (Sum.inr (a, u)) ∧ thr a.1 = v

/-- The set of thresholds of the interval coordinates. -/
def thrSet {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s) : Finset (Fin (s.len + 1)) :=
  by classical exact Finset.univ.filter fun k => ∃ j a u, x j = Sum.inr (Sum.inr (a, u)) ∧ thr a.1 = k

theorem mem_thrSet {s : SimplexCategory} {x : ∀ j, CP (U := U) (A := A) j s} {k : Fin (s.len + 1)} :
    k ∈ thrSet x ↔ ∃ j a u, x j = Sum.inr (Sum.inr (a, u)) ∧ thr a.1 = k := by
  simp [thrSet]

theorem zero_notMem_thrSet {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s) :
    (0 : Fin (s.len + 1)) ∉ thrSet x := by
  rw [mem_thrSet]
  rintro ⟨j, a, u, -, h⟩
  exact thr_ne_zero a.1 a.2 h

/-- The collapsing degeneracy. -/
def collapse {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s) :
    s ⟶ SimplexCategory.mk (thrSet x).card :=
  SimplexCategory.mkHom ⟨fun i => ⟨cnt (thrSet x) i, Nat.lt_succ_of_le (cnt_le_card _ _)⟩,
    fun i i' h => by
      change cnt (thrSet x) i ≤ cnt (thrSet x) i'
      exact cnt_mono _ h⟩

theorem collapse_apply {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s)
    (i : Fin (s.len + 1)) : ((collapse x i : Fin _) : ℕ) = cnt (thrSet x) i := rfl

theorem collapse_surjective {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s) :
    Function.Surjective (collapse x) := by
  intro v
  by_cases hv : (v : ℕ) = 0
  · refine ⟨0, Fin.ext ?_⟩
    rw [collapse_apply, cnt_zero _ (zero_notMem_thrSet x), hv]
  · obtain ⟨k, -, hk⟩ := exists_mem_cnt_eq (thrSet x) (zero_notMem_thrSet x)
      (Nat.one_le_iff_ne_zero.2 hv) (Nat.lt_succ_iff.1 v.2)
    exact ⟨k, Fin.ext (by rw [collapse_apply, hk])⟩

/-- The new label of an interval coordinate with threshold `k`. -/
def collapseLab {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s) {k : Fin (s.len + 1)}
    (hk : k ∈ thrSet x) : Lab (SimplexCategory.mk (thrSet x).card) :=
  ⟨thrLab (collapse x k), thrLab_surjective fun h => by
    have := congrArg Fin.val h
    rw [collapse_apply] at this
    have h1 : 0 < cnt (thrSet x) k :=
      Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨hk, le_rfl⟩⟩
    simp at this; omega⟩

/-- Collapse of one coordinate. -/
def collapseOne {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s) {j : ι}
    (p : CP (U := U) (A := A) j s)
    (hp : ∀ a u, p = Sum.inr (Sum.inr (a, u)) → thr a.1 ∈ thrSet x) :
    CP (U := U) (A := A) j (SimplexCategory.mk (thrSet x).card) :=
  match p, hp with
  | .inl _, _ => .inl ()
  | .inr (.inl a), _ => .inr (.inl a)
  | .inr (.inr (a, u)), hp => .inr (.inr (collapseLab x (hp a u rfl), u))

/-- The collapsed coordinates. -/
def collapsePt {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s) (j : ι) :
    CP (U := U) (A := A) j (SimplexCategory.mk (thrSet x).card) :=
  collapseOne x (x j) fun a u h => mem_thrSet.2 ⟨j, a, u, h, rfl⟩

theorem collapse_comp_lab {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s)
    (a : Lab s) (hk : thr a.1 ∈ thrSet x) : collapse x ≫ thrLab (collapse x (thr a.1)) = a.1 := by
  ext i
  change (((thrLab (collapse x (thr a.1))) (collapse x i) : Fin 2) : ℕ) = ((a.1 i : Fin 2) : ℕ)
  congr 1
  rw [thrLab_apply]
  have : collapse x (thr a.1) ≤ collapse x i ↔ thr a.1 ≤ i := by
    rw [Fin.le_def, collapse_apply, collapse_apply]
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      exact absurd h (not_le.2 (cnt_lt_of_mem _ hk hlt))
    · exact fun h => cnt_mono _ h
  rw [if_congr this rfl rfl]
  have h1 := eq_one_iff_thr_le a.1 a.2 i
  split_ifs with h
  · exact (h1.2 h).symm
  · rcases fin2_cases (a.1 i) with h' | h'
    · exact h'.symm
    · exact absurd (h1.1 h') h

theorem coneMapFun_collapseOne {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s)
    {j : ι} (p : CP (U := U) (A := A) j s)
    (hp : ∀ a u, p = Sum.inr (Sum.inr (a, u)) → thr a.1 ∈ thrSet x) :
    coneMapFun (f j) (collapse x) (collapseOne x p hp) = p := by
  rcases p with _ | a | ⟨a, u⟩
  · rfl
  · rfl
  · simp only [collapseOne, coneMapFun, collapseLab]
    have hc := collapse_comp_lab x a (hp a u rfl)
    rw [dite_eq_left (by rw [hc]; exact a.2)]
    congr 3
    exact Subtype.ext hc

theorem coneMapFun_collapsePt {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s)
    (j : ι) : coneMapFun (f j) (collapse x) (collapsePt x j) = x j :=
  coneMapFun_collapseOne f x (x j) _

theorem collapseOne_ne_inl {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s)
    {j : ι} (p : CP (U := U) (A := A) j s) (hp) (h : p ≠ Sum.inl ()) :
    collapseOne x p hp ≠ Sum.inl () := by
  rcases p with _ | a | ⟨a, u⟩
  · exact absurd rfl h
  · exact Sum.inr_ne_inl
  · exact Sum.inr_ne_inl

theorem collapseOne_inr {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s)
    {j : ι} (a : Lab s) (u : U j) (hp) :
    collapseOne x (j := j) (Sum.inr (Sum.inr (a, u))) hp =
      Sum.inr (Sum.inr (collapseLab x (hp a u rfl), u)) := rfl

theorem isReduced_collapse {s : SimplexCategory} (x : ∀ j, CP (U := U) (A := A) j s) (t : Δ.{u} s)
    (hx : ∀ j, x j ≠ Sum.inl ()) (hpos : ∀ i, 0 < coord t i) :
    IsReduced (collapsePt x) (simplexMap (collapse x) t) where
  noBase j := collapseOne_ne_inl x (x j) _ (hx j)
  pos v := by
    obtain ⟨i, hi⟩ := collapse_surjective x v
    rw [coord_simplexMap]
    exact lt_of_lt_of_le (hpos i) (Finset.single_le_sum (f := fun i => coord t i)
      (fun i _ => coord_nonneg t i) (by simpa using hi))
  jumps v hv := by
    have hv' : (v : ℕ) ≠ 0 := fun h => hv (Fin.ext h)
    obtain ⟨k, hk, hkv⟩ := exists_mem_cnt_eq (thrSet x) (zero_notMem_thrSet x)
      (Nat.one_le_iff_ne_zero.2 hv') (Nat.lt_succ_iff.1 v.2)
    obtain ⟨j, a, u, hj, rfl⟩ := mem_thrSet.1 hk
    have key : ∀ (p : CP (U := U) (A := A) j s) (hp : ∀ a' u', p = Sum.inr (Sum.inr (a', u')) →
        thr a'.1 ∈ thrSet x), p = Sum.inr (Sum.inr (a, u)) →
        ∃ L : Lab (SimplexCategory.mk (thrSet x).card), collapseOne x p hp = Sum.inr (Sum.inr (L, u)) ∧
          L.1 = thrLab (collapse x (thr a.1)) := by
      intro p hp h
      subst h
      exact ⟨_, rfl, rfl⟩
    obtain ⟨L, hL, hLv⟩ := key (x j) _ hj
    refine ⟨j, L, u, hL, ?_⟩
    rw [hLv, thr_thrLab]
    · exact Fin.ext (by rw [collapse_apply, hkv])
    · intro h
      have := congrArg Fin.val h
      rw [collapse_apply, hkv] at this
      exact hv' this

end StableAdams.SimplicialSpaceRealization
