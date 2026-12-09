module

public import StableAdams.Topology.PL.GridInterpolation
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Local affine normal form of a cube in finitely many cell charts

For `f : I^d → Z` (Hausdorff `Z`) and finitely many pairwise disjoint open cell charts
`e_α ≅ ℝ^{a_α}` (`PointedSimplicialSetModel.CellChart` with `e_α` open in `Z`), `cubeLocalAffine` gives a homotopy
`H : f ≃ g` such that

* `H` is fixed at every point whose `f`-image lies outside the union of the charts;
* every point of `f⁻¹(e_α)` stays in `e_α` at all times;
* `g` has finite affine chart data (`PointedSimplicialSetModel.FiniteAffineChartData`) in every chart.

Construction (one chart, `oneChart`): a fine grid of mesh `1/N`, the cubes `K₁` meeting
`f⁻¹(φ⁻¹ B₁)`, their neighbours `K₂`, the piecewise-linear interpolation `g` of the vertex values on
`K₂` (`Kuhn.interp`), the PL cutoff `λ` equal to `1` on `K₁` and `0` on the frontier of `K₂`, and
the homotopy `(1 - v λ) f + v λ g` in chart coordinates.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CubeLocal

open StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Kuhn

variable {d : ℕ}

/-! ### The grid in the cube `I^d` -/

/-- The closed grid cube of `I^d` with lower corner `v / N`. -/
def cubeI (N : ℕ) (v : Fin d → Fin N) : Set (Fin d → I) := cubeToReal ⁻¹' cubeR N v

lemma isClosed_cubeI (N : ℕ) (v : Fin d → Fin N) : IsClosed (cubeI N v) := by
  refine IsClosed.preimage continuous_cubeToReal ?_
  have : cubeR N v = ⋂ i, ({y : Fin d → ℝ | ((v i : ℕ) : ℝ) ≤ N * y i} ∩
      {y | N * y i ≤ (v i : ℕ) + 1}) := by
    ext y; simp [cubeR]
  rw [this]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)

lemma exists_cubeI {N : ℕ} (hN : 0 < N) (x : Fin d → I) : ∃ v, x ∈ cubeI N v := by
  refine ⟨fun i => ⟨min ⌊(N : ℝ) * x i⌋₊ (N - 1), by omega⟩, fun i => ?_⟩
  have hx0 : 0 ≤ (N : ℝ) * x i := mul_nonneg (Nat.cast_nonneg _) (x i).2.1
  have hx1 : (N : ℝ) * x i ≤ N := by
    have := (x i).2.2; nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hN1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN]; simp
  simp only [cubeToReal]
  rcases le_total ⌊(N : ℝ) * x i⌋₊ (N - 1) with h | h
  · rw [min_eq_left h]
    exact ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one _).le⟩
  · rw [min_eq_right h, hN1]
    have : ((N - 1 : ℕ) : ℝ) ≤ ⌊(N : ℝ) * x i⌋₊ := by exact_mod_cast h
    rw [hN1] at this
    exact ⟨by linarith [Nat.floor_le hx0], by linarith⟩

lemma dist_le_of_mem_cubeI {N : ℕ} (hN : 0 < N) {v w : Fin d → Fin N} {x y : Fin d → I}
    (hx : x ∈ cubeI N v) (hy : y ∈ cubeI N w)
    (hvw : ∀ i, ((v i : ℕ) : ℝ) ≤ w i + 1 ∧ ((w i : ℕ) : ℝ) ≤ v i + 1) :
    dist x y ≤ 2 / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  have h1 := hx i; have h2 := hy i; have h3 := hvw i
  simp only [cubeToReal] at h1 h2
  constructor
  · rw [neg_le, le_div_iff₀ hNr]; nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · rw [le_div_iff₀ hNr]; nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma dist_le_of_mem_same_cubeI {N : ℕ} (hN : 0 < N) {v : Fin d → Fin N} {x y : Fin d → I}
    (hx : x ∈ cubeI N v) (hy : y ∈ cubeI N v) : dist x y ≤ 1 / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  have h1 := hx i; have h2 := hy i
  simp only [cubeToReal] at h1 h2
  constructor
  · rw [neg_le, le_div_iff₀ hNr]; nlinarith [h1.1, h1.2, h2.1, h2.2]
  · rw [le_div_iff₀ hNr]; nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- The point of `I^d` at a grid vertex. -/
def vpt {N : ℕ} (hN : 0 < N) (p : Vtx N d) : Fin d → I := fun i =>
  ⟨((p i : ℕ) : ℝ) / N, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
    rw [div_le_one (by exact_mod_cast hN)]; exact_mod_cast (Nat.lt_succ_iff.1 (p i).isLt)⟩

lemma vpt_vplus_mem {N : ℕ} (hN : 0 < N) (v : Fin d → Fin N) (S : Finset (Fin d)) :
    vpt hN (vplus v S) ∈ cubeI N v := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  intro i
  simp only [cubeToReal, vpt, vplus]
  rw [mul_div_cancel₀ _ hNr.ne']
  split_ifs <;> simp

/-- If a vertex hat is positive at a point of a cube, the vertex belongs to that cube. -/
lemma mem_range_vplus_of_hat_pos {N : ℕ} {w : Fin d → Fin N} {y : Fin d → ℝ}
    (hy : y ∈ cubeR N w) (p : Vtx N d) (hp : 0 < hat ((N : ℝ) • y - vr p)) :
    p ∈ Set.range (vplus w) := by
  by_contra h
  rw [hat_eq_zero_off_cube N hy p h] at hp
  exact lt_irrefl _ hp

/-- A convex combination of points near `p` is near `p`. -/
lemma norm_combo_sub_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (s : Finset ι) (w : ι → ℝ) (c : ι → E) (p : E) {r : ℝ} (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (h : ∀ i ∈ s, ‖c i - p‖ < r) :
    ‖∑ i ∈ s, w i • c i - p‖ < r := by
  have hp : p = ∑ i ∈ s, w i • p := by rw [← Finset.sum_smul, hw1, one_smul]
  have hrw : ∑ i ∈ s, w i • c i - p = ∑ i ∈ s, w i • (c i - p) := by
    conv_lhs => rw [hp]
    rw [← Finset.sum_sub_distrib]
    simp only [smul_sub]
  rw [hrw]
  obtain ⟨j, hj, hj0⟩ : ∃ j ∈ s, 0 < w j := by
    by_contra hcon
    push Not at hcon
    have : ∑ i ∈ s, w i ≤ 0 := Finset.sum_nonpos fun i hi => hcon i hi
    linarith
  calc ‖∑ i ∈ s, w i • (c i - p)‖ ≤ ∑ i ∈ s, ‖w i • (c i - p)‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, w i * ‖c i - p‖ := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [norm_smul, Real.norm_of_nonneg (hw0 i hi)]
    _ < ∑ i ∈ s, w i * r := by
        refine Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi).le (hw0 i hi))
          ⟨j, hj, mul_lt_mul_of_pos_left (h j hj) hj0⟩
    _ = r := by rw [← Finset.sum_mul, hw1, one_mul]

/-! ### One chart -/

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] {a : ℕ}

open Classical in
/-- **The construction in one chart.** -/
theorem oneChart (f : C(Fin d → I, Z)) (χ : CellChart Z a) (he : IsOpen χ.e) :
    ∃ (g : C(Fin d → I, Z)) (H : f.Homotopy g),
      (∀ t x, f x ∉ χ.e → H (t, x) = f x) ∧ (∀ t x, f x ∈ χ.e → H (t, x) ∈ χ.e) ∧
        Nonempty (FiniteAffineChartData g χ) := by
  set φ := χ.φ
  -- balls in the chart
  let Bc : ℝ → Set Z := fun r => Subtype.val '' (φ ⁻¹' closedBall 0 r)
  let Bo : ℝ → Set Z := fun r => Subtype.val '' (φ ⁻¹' ball 0 r)
  have hBc : ∀ r, IsCompact (Bc r) := fun r => by
    have : φ ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin a)) r =
        φ.symm '' closedBall 0 r := (congrFun φ.image_symm _).symm
    simp only [Bc]; rw [this]
    exact ((isCompact_closedBall _ _).image φ.symm.continuous).image continuous_subtype_val
  have hBo : ∀ r, IsOpen (Bo r) := fun r =>
    he.isOpenMap_subtype_val _ (isOpen_ball.preimage φ.continuous)
  have mem_Bc : ∀ r x (hx : f x ∈ χ.e), f x ∈ Bc r ↔ ‖φ ⟨f x, hx⟩‖ ≤ r := by
    intro r x hx
    constructor
    · rintro ⟨y, hy, hyx⟩
      have : y = ⟨f x, hx⟩ := Subtype.ext hyx
      subst this; simpa using hy
    · intro h; exact ⟨⟨f x, hx⟩, by simpa using h, rfl⟩
  have mem_Bo : ∀ r x (hx : f x ∈ χ.e), f x ∈ Bo r ↔ ‖φ ⟨f x, hx⟩‖ < r := by
    intro r x hx
    constructor
    · rintro ⟨y, hy, hyx⟩
      have : y = ⟨f x, hx⟩ := Subtype.ext hyx
      subst this; simpa using hy
    · intro h; exact ⟨⟨f x, hx⟩, by simpa using h, rfl⟩
  have hBce : ∀ r, Bc r ⊆ χ.e := fun r => by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hBoe : ∀ r, Bo r ⊆ χ.e := fun r => by rintro _ ⟨y, -, rfl⟩; exact y.2
  -- the chart function along `f`
  let F : (Fin d → I) → EuclideanSpace ℝ (Fin a) := fun x =>
    if h : f x ∈ χ.e then φ ⟨f x, h⟩ else 0
  have hF : ∀ x (hx : f x ∈ χ.e), F x = φ ⟨f x, hx⟩ := fun x hx => dite_eq_left hx
  have hFc : ContinuousOn F (f ⁻¹' χ.e) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (f ⁻¹' χ.e).domRestrict F = fun x : f ⁻¹' χ.e => φ ⟨f x.1, x.2⟩ :=
      funext fun x => hF x.1 x.2
    rw [this]
    exact φ.continuous.comp ((f.continuous.comp continuous_subtype_val).subtype_mk _)
  -- compact and open sets in the cube
  let A₁ := f ⁻¹' Bc 1
  let A₂ := f ⁻¹' Bc 2
  let O := f ⁻¹' Bo 2
  have hA₁ : IsCompact A₁ := ((hBc 1).isClosed.preimage f.continuous).isCompact
  have hA₂ : IsCompact A₂ := ((hBc 2).isClosed.preimage f.continuous).isCompact
  have hO : IsOpen O := (hBo 2).preimage f.continuous
  have hA₁O : A₁ ⊆ O := fun x hx => by
    have hxe := hBce 1 hx
    exact (mem_Bo 2 x hxe).2 (lt_of_le_of_lt ((mem_Bc 1 x hxe).1 hx) (by norm_num))
  have hOA₂ : O ⊆ A₂ := fun x hx => by
    have hxe := hBoe 2 hx
    exact (mem_Bc 2 x hxe).2 ((mem_Bo 2 x hxe).1 hx).le
  have hA₂e : A₂ ⊆ f ⁻¹' χ.e := fun x hx => hBce 2 hx
  obtain ⟨δ₁, hδ₁, hthick⟩ := hA₁.exists_thickening_subset_open hO hA₁O
  obtain ⟨δ₂, hδ₂, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hA₂.uniformContinuousOn_of_continuous (hFc.mono hA₂e)) (1 / 4) (by norm_num)
  -- the mesh
  obtain ⟨N, hNgt⟩ := exists_nat_gt (2 / min δ₁ δ₂)
  have hmin : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hN : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hNgt
    exact_mod_cast this
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h2N : 2 / (N : ℝ) < min δ₁ δ₂ := by
    rw [div_lt_iff₀ hNr]; rw [div_lt_iff₀ hmin] at hNgt; linarith
  have h1N : 1 / (N : ℝ) < δ₂ :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (by norm_num) hNr.le)
      (lt_of_lt_of_le h2N (min_le_right _ _))
  -- the cube sets
  let adj : (Fin d → Fin N) → (Fin d → Fin N) → Prop := fun v w =>
    ∀ i, ((v i : ℕ) : ℝ) ≤ (w i : ℕ) + 1 ∧ ((w i : ℕ) : ℝ) ≤ (v i : ℕ) + 1
  let Sel₁ : Finset (Fin d → Fin N) := Finset.univ.filter fun v => (cubeI N v ∩ A₁).Nonempty
  let Sel₂ : Finset (Fin d → Fin N) := Finset.univ.filter fun w => ∃ v ∈ Sel₁, adj v w
  let K₁ : Set (Fin d → I) := ⋃ v ∈ Sel₁, cubeI N v
  let K₂ : Set (Fin d → I) := ⋃ w ∈ Sel₂, cubeI N w
  have hadj_refl : ∀ v, adj v v := fun v i => ⟨by linarith, by linarith⟩
  have hK₁₂ : K₁ ⊆ K₂ := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hv, hadj_refl v⟩, hxv⟩
  have hK₂O : K₂ ⊆ O := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
    obtain ⟨v, hv, hvw⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨y, hyv, hyA⟩ := (Finset.mem_filter.1 hv).2
    apply hthick
    rw [mem_thickening_iff]
    exact ⟨y, hyA, lt_of_le_of_lt (dist_le_of_mem_cubeI hN hxw hyv fun i => ⟨(hvw i).2, (hvw i).1⟩)
      (lt_of_lt_of_le h2N (min_le_left _ _))⟩
  have hK₂e : K₂ ⊆ f ⁻¹' χ.e := fun x hx => hBoe 2 (hK₂O hx)
  have hK₂c : IsClosed K₂ := Set.Finite.isClosed_biUnion (Finset.finite_toSet _)
    fun w _ => isClosed_cubeI N w
  have hosc : ∀ w ∈ Sel₂, ∀ x ∈ cubeI N w, ∀ y ∈ cubeI N w, dist (F x) (F y) < 1 / 4 := by
    intro w hw x hx y hy
    have hxK : x ∈ K₂ := mem_iUnion₂.2 ⟨w, hw, hx⟩
    have hyK : y ∈ K₂ := mem_iUnion₂.2 ⟨w, hw, hy⟩
    exact hunif x (hOA₂ (hK₂O hxK)) y (hOA₂ (hK₂O hyK))
      (lt_of_le_of_lt (dist_le_of_mem_same_cubeI hN hx hy) h1N)
  have hmemK₁ : ∀ x ∈ A₁, x ∈ K₁ := by
    intro x hx
    obtain ⟨v, hv⟩ := exists_cubeI hN x
    exact mem_iUnion₂.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hv, hx⟩, hv⟩
  -- interpolation and cutoff
  let c : Vtx N d → EuclideanSpace ℝ (Fin a) := fun p => F (vpt hN p)
  let V₁ : Finset (Vtx N d) := Finset.univ.filter fun p => ∃ v ∈ Sel₁, p ∈ Set.range (vplus v)
  let gI : (Fin d → I) → EuclideanSpace ℝ (Fin a) := fun x => interp N c (cubeToReal x)
  let lam : (Fin d → I) → ℝ := fun x => ∑ p ∈ V₁, hat ((N : ℝ) • cubeToReal x - vr p)
  have hgIc : Continuous gI := (continuous_interp N c).comp continuous_cubeToReal
  have hlamc : Continuous lam := continuous_finsetSum _ fun p _ =>
    continuous_hat.comp (((continuous_cubeToReal).const_smul (N : ℝ)).sub continuous_const)
  have hsum1 : ∀ x, ∑ p : Vtx N d, hat ((N : ℝ) • cubeToReal x - vr p) = 1 := fun x => by
    obtain ⟨v, hv⟩ := exists_cubeI hN x
    exact sum_hat_grid N hv
  have hlam01 : ∀ x, 0 ≤ lam x ∧ lam x ≤ 1 := fun x => by
    refine ⟨Finset.sum_nonneg fun p _ => hat_nonneg _, ?_⟩
    rw [← hsum1 x]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hat_nonneg _
  have hlam1 : ∀ x ∈ K₁, lam x = 1 := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hx
    rw [← hsum1 x, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p => ∃ v ∈ Sel₁, p ∈ Set.range (vplus v))]
    have : ∑ p ∈ Finset.univ.filter (fun p => ¬ ∃ v ∈ Sel₁, p ∈ Set.range (vplus v)),
        hat ((N : ℝ) • cubeToReal x - vr p) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      by_contra hne
      exact (Finset.mem_filter.1 hp).2 ⟨v, hv, mem_range_vplus_of_hat_pos hxv p
        (lt_of_le_of_ne (hat_nonneg _) (Ne.symm hne))⟩
    rw [this, add_zero]
  have hlam0 : ∀ w, w ∉ Sel₂ → ∀ x ∈ cubeI N w, lam x = 0 := by
    intro w hw x hxw
    refine Finset.sum_eq_zero fun p hp => ?_
    by_contra hne
    obtain ⟨v, hv, S, rfl⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨T, hT⟩ := mem_range_vplus_of_hat_pos hxw _ (lt_of_le_of_ne (hat_nonneg _) (Ne.symm hne))
    apply hw
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hv, fun i => ?_⟩
    have hval : (((vplus w T) i : Fin (N + 1)) : ℕ) = (((vplus v S) i : Fin (N + 1)) : ℕ) :=
      congrArg (fun q : Vtx N d => ((q i : Fin (N + 1)) : ℕ)) hT
    simp only [vplus] at hval
    split_ifs at hval <;> simp only [Fin.val_succ, Fin.val_castSucc] at hval <;>
      constructor <;> norm_cast <;> omega
  have hfront : ∀ x ∈ K₂, x ∈ closure K₂ᶜ → lam x = 0 := by
    intro x _ hx
    have hsub : K₂ᶜ ⊆ ⋃ w ∈ Finset.univ.filter (fun w => w ∉ Sel₂), cubeI N w := by
      intro y hy
      obtain ⟨w, hw⟩ := exists_cubeI hN y
      refine mem_iUnion₂.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hw2 => hy ?_⟩, hw⟩
      exact mem_iUnion₂.2 ⟨w, hw2, hw⟩
    have hcl : IsClosed (⋃ w ∈ Finset.univ.filter (fun w => w ∉ Sel₂), cubeI N w) :=
      Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun w _ => isClosed_cubeI N w
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 (closure_minimal hsub hcl hx)
    exact hlam0 w (Finset.mem_filter.1 hw).2 x hxw
  -- the homotopy
  let comb : unitInterval × (Fin d → I) → EuclideanSpace ℝ (Fin a) := fun q =>
    (1 - (q.1 : ℝ) * lam q.2) • F q.2 + ((q.1 : ℝ) * lam q.2) • gI q.2
  let Hf : unitInterval × (Fin d → I) → Z := fun q =>
    if q.2 ∈ K₂ then ((φ.symm (comb q) : χ.e) : Z) else f q.2
  have hcomb_c : ContinuousOn comb (Prod.snd ⁻¹' K₂) := by
    have hFK : ContinuousOn (fun q : unitInterval × (Fin d → I) => F q.2) (Prod.snd ⁻¹' K₂) :=
      (hFc.mono hK₂e).comp continuous_snd.continuousOn fun q hq => hq
    have ht : Continuous fun q : unitInterval × (Fin d → I) => (q.1 : ℝ) * lam q.2 :=
      (continuous_subtype_val.comp continuous_fst).mul (hlamc.comp continuous_snd)
    exact ((continuous_const.sub ht).continuousOn.smul hFK).add
      (ht.smul (hgIc.comp continuous_snd)).continuousOn
  have hfr : ∀ q ∈ (Prod.snd ⁻¹' K₂ : Set (unitInterval × (Fin d → I))),
      q.2 ∈ closure K₂ᶜ → ((φ.symm (comb q) : χ.e) : Z) = f q.2 := by
    intro q hq hcl
    have hl : lam q.2 = 0 := hfront q.2 hq hcl
    simp only [comb, hl, mul_zero, sub_zero, one_smul, zero_smul, add_zero]
    rw [hF q.2 (hK₂e hq), Homeomorph.symm_apply_apply]
  have hHc : Continuous Hf := by
    rw [← continuousOn_univ]
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro q ⟨-, hq⟩
      have hq1 : q ∈ closure {q : unitInterval × (Fin d → I) | q.2 ∈ K₂} := frontier_subset_closure hq
      have hq2 : q ∈ closure {q : unitInterval × (Fin d → I) | ¬ q.2 ∈ K₂} := by
        have : q ∈ closure ({q : unitInterval × (Fin d → I) | q.2 ∈ K₂}ᶜ) := by
          rw [closure_compl]; exact hq.2
        exact this
      have hc1 : (Prod.snd ⁻¹' K₂ : Set (unitInterval × (Fin d → I))) =
          {q | q.2 ∈ K₂} := rfl
      have hq1' : q.2 ∈ K₂ := by
        rw [← hc1, (hK₂c.preimage continuous_snd).closure_eq] at hq1; exact hq1
      have hq2' : q.2 ∈ closure K₂ᶜ := by
        have := map_mem_closure continuous_snd hq2 (t := K₂ᶜ) fun r hr => hr
        exact this
      exact hfr q hq1' hq2'
    · have hcl : closure {q : unitInterval × (Fin d → I) | q.2 ∈ K₂} = Prod.snd ⁻¹' K₂ :=
        (hK₂c.preimage continuous_snd).closure_eq
      rw [hcl, univ_inter]
      exact continuous_subtype_val.comp_continuousOn
        (φ.symm.continuous.comp_continuousOn hcomb_c)
    · exact (f.continuous.comp continuous_snd).continuousOn
  let g : C(Fin d → I, Z) := ⟨fun x => Hf (1, x), hHc.comp (continuous_const.prodMk continuous_id)⟩
  have hHf0 : ∀ x, Hf (0, x) = f x := by
    intro x
    simp only [Hf]
    split_ifs with hx
    · simp only [comb, Set.Icc.coe_zero, zero_mul, sub_zero, one_smul, zero_smul, add_zero]
      rw [hF x (hK₂e hx), Homeomorph.symm_apply_apply]
    · rfl
  let H : f.Homotopy g :=
    { toFun := Hf
      continuous_toFun := hHc
      map_zero_left := hHf0
      map_one_left := fun _ => rfl }
  have hHfix : ∀ t x, f x ∉ χ.e → H (t, x) = f x := by
    intro t x hx
    change Hf (t, x) = f x
    simp only [Hf, ite_eq_right (fun h => hx (hK₂e h))]
  have hHe : ∀ t x, f x ∈ χ.e → H (t, x) ∈ χ.e := by
    intro t x hx
    change Hf (t, x) ∈ χ.e
    simp only [Hf]
    split_ifs
    · exact Subtype.prop _
    · exact hx
  refine ⟨g, H, hHfix, hHe, ⟨?_⟩⟩
  -- the affine chart data
  have hgK₂ : ∀ x ∈ K₂, g x = ((φ.symm (comb (1, x)) : χ.e) : Z) := fun x hx => by
    change Hf (1, x) = _
    simp only [Hf, ite_eq_left hx]
  have hgK₂e : ∀ x ∈ K₂, g x ∈ χ.e := fun x hx => by rw [hgK₂ x hx]; exact Subtype.prop _
  have hφg : ∀ x (hx : x ∈ K₂), φ ⟨g x, hgK₂e x hx⟩ = comb (1, x) := by
    intro x hx
    have : (⟨g x, hgK₂e x hx⟩ : χ.e) = φ.symm (comb (1, x)) := Subtype.ext (hgK₂ x hx)
    rw [this, Homeomorph.apply_symm_apply]
  let piece : {v // v ∈ Sel₁} × Equiv.Perm (Fin d) → ClosedGridSimplex d :=
    fun i => gridSimplex N hN i.1.1 i.2
  have hcarrier : ∀ i, (piece i).carrier ⊆ cubeI N i.1.1 := fun i x hx =>
    realSet_subset_cubeR N hN _ _ hx
  have hKK₁ : (⋃ i, (piece i).carrier) = K₁ := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact mem_iUnion₂.2 ⟨i.1.1, i.1.2, hcarrier i hi⟩
    · intro hx
      obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hx
      obtain ⟨τ, hτ⟩ := exists_simplex N hN hxv
      exact mem_iUnion.2 ⟨(⟨v, hv⟩, τ), hτ⟩
  have hmaps : ∀ x ∈ (⋃ i, (piece i).carrier), g x ∈ χ.e := fun x hx =>
    hgK₂e x (hK₁₂ (hKK₁ ▸ hx))
  refine
    { ι := {v // v ∈ Sel₁} × Equiv.Perm (Fin d)
      piece := piece
      K := ⋃ i, (piece i).carrier
      K_eq := rfl
      U := φ ⁻¹' ball 0 (1 / 2)
      isOpen_U := isOpen_ball.preimage φ.continuous
      nonempty_U := ⟨φ.symm 0, by simp⟩
      mapsTo := hmaps
      affine := ?_
      preimage_U := ?_ }
  · intro i
    obtain ⟨A, hA⟩ := affOn_interp N c hN i.1.1 i.2
    refine ⟨A, fun x hx => ?_⟩
    have hxK₁ : x ∈ K₁ := hKK₁ ▸ mem_iUnion.2 ⟨i, hx⟩
    rw [hφg x (hK₁₂ hxK₁)]
    simp only [comb, Set.Icc.coe_one, one_mul, hlam1 x hxK₁, sub_self, zero_smul, zero_add,
      one_smul]
    exact hA _ hx
  · intro x hx hU
    rw [hKK₁]
    by_contra hxK
    have hxA₁ : x ∉ A₁ := fun h => hxK (hmemK₁ x h)
    have hU' : ‖φ ⟨g x, hx⟩‖ < 1 / 2 := by simpa using hU
    by_cases hx2 : x ∈ K₂
    · have hxe : f x ∈ χ.e := hK₂e hx2
      have hFx : 1 < ‖F x‖ := by
        rw [hF x hxe]
        by_contra hle
        exact hxA₁ ((mem_Bc 1 x hxe).2 (not_lt.mp hle))
      obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx2
      have hgI : ‖gI x - F x‖ < 1 / 4 := by
        change ‖interp N c (cubeToReal x) - F x‖ < 1 / 4
        rw [interp_cube N c hxw]
        refine norm_combo_sub_lt _ _ _ _ (fun S _ => hat_nonneg _)
          (sum_hat_cube (zc_mem_unitCube N hxw)) fun S _ => ?_
        rw [← dist_eq_norm]
        rw [dist_comm]
        exact hosc w hw x hxw _ (vpt_vplus_mem hN w S)
      have hφ : φ ⟨g x, hx⟩ = F x + (lam x) • (gI x - F x) := by
        have := hφg x hx2
        rw [show (⟨g x, hx⟩ : χ.e) = ⟨g x, hgK₂e x hx2⟩ from rfl, this]
        simp only [comb, Set.Icc.coe_one, one_mul, smul_sub, sub_smul, one_smul]
        abel
      have hle : ‖(lam x) • (gI x - F x)‖ < 1 / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (hlam01 x).1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hlam01 x).2) hgI
      have : 3 / 4 < ‖φ ⟨g x, hx⟩‖ := by
        rw [hφ]
        have := norm_sub_norm_le (F x) (-(lam x • (gI x - F x)))
        rw [sub_neg_eq_add, norm_neg] at this
        linarith
      linarith
    · have hgf : g x = f x := by
        change Hf (1, x) = f x
        simp only [Hf, ite_eq_right hx2]
      have hxe : f x ∈ χ.e := hgf ▸ hx
      apply hxA₁
      rw [mem_preimage, mem_Bc 1 x hxe]
      have : (⟨g x, hx⟩ : χ.e) = ⟨f x, hxe⟩ := Subtype.ext hgf
      rw [this] at hU'
      linarith

/-! ### Finitely many disjoint charts -/

/-- Chart data transfer along a deformation supported in a disjoint chart. -/
def transferData {a b : ℕ} {g g' : C(Fin d → I, Z)} {χ : CellChart Z a} {χ' : CellChart Z b}
    (hdisj : Disjoint χ.e χ'.e) (hfix : ∀ x, g x ∉ χ'.e → g' x = g x)
    (hin : ∀ x, g x ∈ χ'.e → g' x ∈ χ'.e) (D : FiniteAffineChartData g χ) :
    FiniteAffineChartData g' χ where
  ι := D.ι
  fintype := D.fintype
  piece := D.piece
  K := D.K
  K_eq := D.K_eq
  U := D.U
  isOpen_U := D.isOpen_U
  nonempty_U := D.nonempty_U
  mapsTo x hx := by
    rw [hfix x (Set.disjoint_left.1 hdisj (D.mapsTo x hx))]; exact D.mapsTo x hx
  affine i := by
    obtain ⟨A, hA⟩ := D.affine i
    refine ⟨A, fun x hx => ?_⟩
    have hxK : x ∈ D.K := D.K_eq ▸ mem_iUnion.2 ⟨i, hx⟩
    have := hfix x (Set.disjoint_left.1 hdisj (D.mapsTo x hxK))
    rw [← hA x hx]
    congr 2
  preimage_U x hx hU := by
    have hgx : g x ∉ χ'.e := fun h => Set.disjoint_left.1 hdisj hx (hin x h)
    have h := hfix x hgx
    have hx' : g x ∈ χ.e := h ▸ hx
    exact D.preimage_U x hx' (by
      have : (⟨g x, hx'⟩ : χ.e) = ⟨g' x, hx⟩ := Subtype.ext h.symm
      rw [this]; exact hU)

/-- **Local affine normal form in finitely many disjoint open cell charts.** -/
theorem cubeLocalAffine {A : Type} [Fintype A] {a : A → ℕ} (f : C(Fin d → I, Z))
    (χ : ∀ α, CellChart Z (a α)) (he : ∀ α, IsOpen (χ α).e)
    (hdisj : Pairwise fun α β => Disjoint (χ α).e (χ β).e) :
    ∃ (g : C(Fin d → I, Z)) (H : f.Homotopy g),
      (∀ t x, (∀ α, f x ∉ (χ α).e) → H (t, x) = f x) ∧
      (∀ α t x, f x ∈ (χ α).e → H (t, x) ∈ (χ α).e) ∧
      ∀ α, Nonempty (FiniteAffineChartData g (χ α)) := by
  classical
  suffices key : ∀ s : Finset A, ∃ (g : C(Fin d → I, Z)) (H : f.Homotopy g),
      (∀ t x, (∀ α ∈ s, f x ∉ (χ α).e) → H (t, x) = f x) ∧
      (∀ α ∈ s, ∀ t x, f x ∈ (χ α).e → H (t, x) ∈ (χ α).e) ∧
      ∀ α ∈ s, Nonempty (FiniteAffineChartData g (χ α)) by
    obtain ⟨g, H, h1, h2, h3⟩ := key Finset.univ
    exact ⟨g, H, fun t x hx => h1 t x fun α _ => hx α, fun α => h2 α (Finset.mem_univ _),
      fun α => h3 α (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨f, ContinuousMap.Homotopy.refl f, fun _ _ _ => rfl, fun α hα => absurd hα (by simp),
      fun α hα => absurd hα (by simp)⟩
  | insert β s hβ ih =>
    obtain ⟨g, H, hfix, hin, hdata⟩ := ih
    obtain ⟨g', H', hfix', hin', hdata'⟩ := oneChart g (χ β) (he β)
    have hg : ∀ x, g x = H (1, x) := fun x => (H.apply_one x).symm
    have hg' : ∀ x, g' x = H' (1, x) := fun x => (H'.apply_one x).symm
    -- `f x ∈ e_β` is unmoved by `H`
    have hβfix : ∀ t x, f x ∈ (χ β).e → H (t, x) = f x := fun t x hx =>
      hfix t x fun α hα hxα => Set.disjoint_left.1
        (hdisj (fun h : α = β => hβ (h ▸ hα))) hxα hx
    have htr : ∀ (P : Z → Prop) x, (∀ t, P (H (t, x))) → (∀ t, P (H' (t, x))) →
        ∀ t, P ((H.trans H') (t, x)) := by
      intro P x h1 h2 t
      rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs
      · exact h1 _
      · exact h2 _
    refine ⟨g', H.trans H', fun t x hx => ?_, fun α hα t x hx => ?_, fun α hα => ?_⟩
    · have h1 : ∀ t, H (t, x) = f x := fun t => hfix t x fun α hα' =>
        hx α (Finset.mem_insert_of_mem hα')
      have hgx : g x = f x := by rw [hg]; exact h1 1
      have h2 : ∀ t, H' (t, x) = f x := fun t => by
        rw [hfix' t x (by rw [hgx]; exact hx β (Finset.mem_insert_self _ _)), hgx]
      exact htr (· = f x) x h1 h2 t
    · rcases Finset.mem_insert.1 hα with rfl | hα
      · have h1 : ∀ t, H (t, x) ∈ (χ α).e := fun t => by rw [hβfix t x hx]; exact hx
        have hgx : g x ∈ (χ α).e := by rw [hg]; exact h1 1
        exact htr (· ∈ (χ α).e) x h1 (fun t => hin' t x hgx) t
      · have h1 : ∀ t, H (t, x) ∈ (χ α).e := fun t => hin α hα t x hx
        have hgx : g x ∈ (χ α).e := by rw [hg]; exact h1 1
        have hne : α ≠ β := fun h => hβ (h ▸ hα)
        have hgβ : g x ∉ (χ β).e := Set.disjoint_left.1 (hdisj hne) hgx
        exact htr (· ∈ (χ α).e) x h1 (fun t => by rw [hfix' t x hgβ]; exact hgx) t
    · rcases Finset.mem_insert.1 hα with rfl | hα
      · exact hdata'
      · have hne : α ≠ β := fun h => hβ (h ▸ hα)
        obtain ⟨D⟩ := hdata α hα
        exact ⟨transferData (hdisj hne) (fun x hx => by rw [hg', hfix' 1 x hx])
          (fun x hx => by rw [hg']; exact hin' 1 x hx) D⟩

end StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CubeLocal
