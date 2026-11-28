module

public import StableAdams.AlgebraicTopology.SimplicialComplex.Realization.MetricComparison
public import Mathlib.Tactic.Bound
public import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Tactic.Basify
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local contraction of triad path spaces of a metric realization

For `P = P_m(K)` and subcomplexes `L₀, L₁`, the space `Triad K L₀ L₁` of paths `γ : C(I, P)` with
`γ 0 ∈ P_m(L₀)` and `γ 1 ∈ P_m(L₁)` carries the compact-open subspace topology, which is the
topology of the uniform metric (`triad_topology_eq`).
`WT` is the set of pairs pointwise in `W`; it is open and contains the diagonal. The pointwise
interpolation `lamT (f, g, s) t = lam (f t, g t, s)` is a continuous map `WT × I → Triad`, from the
first to the second path, constant on the diagonal. Each path `f` has an open neighbourhood `N f`,
cut out by an equal subdivision of `I` that is finer than a Lebesgue number of the pulled-back
open-star cover, with `N f ×ˢ N f ⊆ WT` and `N f` convex for `lamT`.
-/

open Set Topology Function Metric

open scoped Classical unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Realization

variable {J : Type u} (K L₀ L₁ : SimplicialFiltration.AbstractSimplicialComplex J)

/-- The paths in `P_m(K)` starting in `P_m(L₀)` and ending in `P_m(L₁)`. -/
def triadSet : Set C(I, Pm K) :=
  {γ | (val (γ 0)).support ∈ L₀.faces ∧ (val (γ 1)).support ∈ L₁.faces}

/-- The triad path space, with the compact-open subspace topology. -/
abbrev Triad : Type u := triadSet K L₀ L₁

/-- The metric topology on the triad space is its compact-open subspace topology. -/
theorem triad_topology_eq :
    (UniformSpace.toTopologicalSpace : TopologicalSpace (Triad K L₀ L₁)) =
      instTopologicalSpaceSubtype := rfl

/-- Pairs of triad paths that are pointwise in `W`. -/
def WT : Set (Triad K L₀ L₁ × Triad K L₀ L₁) := {q | ∀ t, (q.1.1 t, q.2.1 t) ∈ W K}

variable {K L₀ L₁}

/-- The pointwise pairing `T × T → C(I, P × P)`. -/
def pairPath (q : Triad K L₀ L₁ × Triad K L₀ L₁) : C(I, Pm K × Pm K) := q.1.1.prodMk q.2.1

theorem continuous_pairPath : Continuous (pairPath (K := K) (L₀ := L₀) (L₁ := L₁)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h1 : Continuous fun p : (Triad K L₀ L₁ × Triad K L₀ L₁) × I => p.1.1.1 p.2 :=
    continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
  have h2 : Continuous fun p : (Triad K L₀ L₁ × Triad K L₀ L₁) × I => p.1.2.1 p.2 :=
    continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  exact h1.prodMk h2

theorem isOpen_WT : IsOpen (WT K L₀ L₁) := by
  have h : WT K L₀ L₁ = pairPath ⁻¹' {γ | MapsTo γ univ (W K)} := by
    ext q; simp [WT, pairPath, MapsTo]
  rw [h]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_W).preimage continuous_pairPath

/-- The pointwise point of `W` at time `t`. -/
def wAt (q : WT K L₀ L₁) (t : I) : W K := ⟨(q.1.1.1 t, q.1.2.1 t), q.2 t⟩

/-- The pointwise interpolation `Λ(f, g, s)(t) = λ(f t, g t, s)`, as a path. -/
def lamPath (q : WT K L₀ L₁) (s : I) : C(I, Pm K) where
  toFun t := lam K (wAt q t, s)
  continuous_toFun := (lam K).continuous.comp
    ((Continuous.subtype_mk ((q.1.1.1.continuous).prodMk q.1.2.1.continuous) _).prodMk
      continuous_const)

theorem lamPath_mem (q : WT K L₀ L₁) (s : I) : lamPath q s ∈ triadSet K L₀ L₁ :=
  ⟨lam_support_mem L₀ (wAt q 0) q.1.1.2.1 q.1.2.2.1 s,
    lam_support_mem L₁ (wAt q 1) q.1.1.2.2 q.1.2.2.2 s⟩

variable (K L₀ L₁) in
/-- The interpolation `Λ : WT × I → T`. -/
def lamT : C(WT K L₀ L₁ × I, Triad K L₀ L₁) where
  toFun p := ⟨lamPath p.1 p.2, lamPath_mem p.1 p.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    have hw : Continuous fun r : (WT K L₀ L₁ × I) × I => wAt r.1.1 r.2 := by
      refine Continuous.subtype_mk ?_ _
      have hq : Continuous fun r : (WT K L₀ L₁ × I) × I => r.1.1.1 :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
      exact (continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_fst.comp hq)).prodMk continuous_snd)).prodMk
        (continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_snd.comp hq)).prodMk continuous_snd))
    exact (lam K).continuous.comp (hw.prodMk (continuous_snd.comp continuous_fst))

theorem lamT_apply (q : WT K L₀ L₁) (s t : I) : (lamT K L₀ L₁ (q, s)).1 t = lam K (wAt q t, s) :=
  rfl

theorem lamT_zero (q : WT K L₀ L₁) : lamT K L₀ L₁ (q, 0) = q.1.1 :=
  Subtype.ext (ContinuousMap.ext fun t => lam_zero (wAt q t))

theorem lamT_one (q : WT K L₀ L₁) : lamT K L₀ L₁ (q, 1) = q.1.2 :=
  Subtype.ext (ContinuousMap.ext fun t => lam_one (wAt q t))

theorem lamT_diag (q : WT K L₀ L₁) (hq : q.1.1 = q.1.2) (s : I) : lamT K L₀ L₁ (q, s) = q.1.1 :=
  Subtype.ext (ContinuousMap.ext fun t => lam_diag (wAt q t) (by simp [wAt, hq]) s)

/-! ### The convex neighbourhoods -/

/-- The `i`-th closed interval `[i/n, (i+1)/n]` of the equal subdivision of `I` into `n` pieces. -/
def piece (n : ℕ) (i : ℕ) : Set I := {t | (i : ℝ) / n ≤ t ∧ (t : ℝ) ≤ (i + 1) / n}

theorem isCompact_piece (n i : ℕ) : IsCompact (piece n i) :=
  (isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const) |>.isCompact

/-- The pieces `i < n` cover `I` when `0 < n`. -/
theorem exists_piece {n : ℕ} (hn : 0 < n) (t : I) : ∃ i < n, t ∈ piece n i := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have ht0 := t.2.1; have ht1 := t.2.2
  by_cases hlt : ⌊(t : ℝ) * n⌋₊ < n
  · refine ⟨_, hlt, ?_, ?_⟩
    · rw [div_le_iff₀ hn']; exact Nat.floor_le (mul_nonneg ht0 hn'.le)
    · rw [le_div_iff₀ hn']; exact (Nat.lt_floor_add_one _).le
  · refine ⟨n - 1, Nat.sub_lt hn one_pos, ?_, ?_⟩
    · rw [div_le_iff₀ hn']
      have h1 : n ≤ ⌊(t : ℝ) * n⌋₊ := not_lt.1 hlt
      have h2 : (n : ℝ) ≤ t * n := (Nat.cast_le.2 h1).trans (Nat.floor_le (mul_nonneg ht0 hn'.le))
      have h3 : ((n - 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 (Nat.sub_le n 1)
      linarith
    · rw [Nat.cast_pred hn, sub_add_cancel, div_self hn'.ne']; exact ht1

/-- Points of a piece of mesh `1/n < δ` lie in the ball of radius `δ` around its left end. -/
theorem piece_subset_ball {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 1 / (n : ℝ) < δ) {i : ℕ}
    (hi : i < n) : piece n i ⊆ ball (⟨(i : ℝ) / n, div_nonneg (Nat.cast_nonneg i)
      (Nat.cast_nonneg n), (div_le_one (Nat.cast_pos.2 hn)).2 (Nat.cast_le.2 hi.le)⟩ : I) δ := by
  intro t ht
  rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
  have h : ((i : ℝ) + 1) / n = i / n + 1 / n := by ring
  obtain ⟨h1, h2⟩ := ht
  constructor <;> simp only at * <;> linarith

/-- The data of a convex neighbourhood of `f`: a subdivision index `n` and star labels `j i`. -/
theorem exists_subdivision (f : C(I, Pm K)) :
    ∃ n > 0, ∃ j : ℕ → J, ∀ i < n, MapsTo f (piece n i) (S K (j i)) := by
  have hcov : (univ : Set I) ⊆ ⋃ k, f ⁻¹' S K k := fun t _ => by
    obtain ⟨k, hk⟩ := support_val_nonempty (f t)
    exact mem_iUnion.2 ⟨k, val_pos_of_mem hk⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun k => (isOpen_S k).preimage f.continuous) hcov
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hn0 : 0 < n + 1 := Nat.succ_pos n
  have hδ' : 1 / ((n + 1 : ℕ) : ℝ) < δ := by push_cast; exact hn
  have hj : ∀ i, ∃ k : J, i < n + 1 → MapsTo f (piece (n + 1) i) (S K k) := by
    intro i
    by_cases hi : i < n + 1
    · obtain ⟨k, hk⟩ := hball _ (mem_univ (⟨(i : ℝ) / (n + 1 : ℕ), div_nonneg (Nat.cast_nonneg i)
        (Nat.cast_nonneg _), (div_le_one (Nat.cast_pos.2 hn0)).2 (Nat.cast_le.2 hi.le)⟩ : I))
      exact ⟨k, fun _ t ht => hk (piece_subset_ball hn0 hδ' hi ht)⟩
    · obtain ⟨k, _⟩ := support_val_nonempty (f 0)
      exact ⟨k, fun h => absurd h hi⟩
  choose j hj using hj
  exact ⟨n + 1, hn0, j, fun i hi => hj i hi⟩

/-- The open set `T ∩ ⋂_{i<n} [D_i, S_{j i}]`. -/
def triadNbhd (n : ℕ) (j : ℕ → J) : Set (Triad K L₀ L₁) :=
  {g | ∀ i < n, MapsTo g.1 (piece n i) (S K (j i))}

theorem isOpen_triadNbhd (n : ℕ) (j : ℕ → J) : IsOpen (triadNbhd (K := K) (L₀ := L₀) (L₁ := L₁) n j) := by
  have h : triadNbhd (K := K) (L₀ := L₀) (L₁ := L₁) n j =
      ⋂ i ∈ Finset.range n, Subtype.val ⁻¹' {γ : C(I, Pm K) | MapsTo γ (piece n i) (S K (j i))} := by
    ext g; simp [triadNbhd]
  rw [h]
  exact isOpen_biInter_finset fun i _ =>
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_piece n i) (isOpen_S _)).preimage
      continuous_subtype_val

theorem triadNbhd_prod_subset_WT {n : ℕ} (hn : 0 < n) (j : ℕ → J) :
    triadNbhd (K := K) (L₀ := L₀) (L₁ := L₁) n j ×ˢ triadNbhd n j ⊆ WT K L₀ L₁ := by
  rintro ⟨g, h⟩ ⟨hg, hh⟩ t
  obtain ⟨i, hi, ht⟩ := exists_piece hn t
  exact S_prod_subset_W (j i) ⟨hg i hi ht, hh i hi ht⟩

theorem lamT_mem_triadNbhd {n : ℕ} (j : ℕ → J) (q : WT K L₀ L₁) (hq : q.1 ∈ triadNbhd n j ×ˢ triadNbhd n j)
    (s : I) : lamT K L₀ L₁ (q, s) ∈ triadNbhd n j := fun i hi t ht =>
  lam_mem_S (wAt q t) ⟨hq.1 i hi ht, hq.2 i hi ht⟩ s

/-- Every triad path has an open `Λ`-convex neighbourhood inside the diagonal neighbourhood. -/
theorem exists_convex_nbhd (f : Triad K L₀ L₁) :
    ∃ N : Set (Triad K L₀ L₁), IsOpen N ∧ f ∈ N ∧ N ×ˢ N ⊆ WT K L₀ L₁ ∧
      ∀ q : WT K L₀ L₁, q.1 ∈ N ×ˢ N → ∀ s, lamT K L₀ L₁ (q, s) ∈ N := by
  obtain ⟨n, hn, j, hj⟩ := exists_subdivision f.1
  exact ⟨triadNbhd n j, isOpen_triadNbhd n j, hj, triadNbhd_prod_subset_WT hn j, lamT_mem_triadNbhd j⟩

end StableAdams.ArithmeticFractureSquare.Realization
