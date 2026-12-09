module

public import StableAdams.Topology.CWComplex.Classical.Cylinder
public import StableAdams.Topology.CWComplex.Classical.ZeroCellRefinement
public import StableAdams.Topology.Homotopy.Telescope.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.CWComplex.CellularApproximation.Relative
import StableAdams.Topology.Homotopy.Telescope.ObjectwiseHomotopyEquiv
import StableAdams.Topology.Homotopy.Telescope.QuotientTopology
import StableAdams.Topology.Homotopy.Cofibration.WellPointedHomotopyEquiv

@[expose] public section

/-!
# The cellular telescope

* `instT2SpaceTel`: the ordinary telescope of Hausdorff spaces is Hausdorff.
* `telCW`: for cellular maps `fₙ : Wₙ → Wₙ₊₁` between Hausdorff CW complexes (classical Mathlib
  `CWComplex` structures on `univ`, arbitrarily many cells), the telescope carries the CW
  structure whose cells are the vertex copies `iₙ(e)` of the cells `e` of `Wₙ` and the vertical
  cells `vₙ(e × (0,1))`, with characteristic maps from the product-cell model of `CWCylinder`.
* `telCW_basepoint_isVertex`: a vertex basepoint of `W₀` gives a `0`-cell at height zero.
* `hasPointedCWType_tel`: the telescope of spaces of pointed Hausdorff CW homotopy type has
  pointed Hausdorff CW homotopy type, with no well-pointedness hypothesis.
-/

open Set Metric Topology unitInterval StableAdams.ArithmeticFractureSquare.CWCylinder StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Telescope

/-! ### Identifications in the telescope -/

section Points

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] {f : ∀ n, C(X n, X (n + 1))}

theorem height_incl (n : ℕ) (x : X n) : height (incl (f := f) n x) = n := by
  change (n : ℝ) + ((0 : I) : ℝ) = n
  simp

theorem strip_inj_of_ne_one {n : ℕ} {a b : X n} {r : I} (hr : r ≠ 1)
    (h : strip (f := f) n (b, r) = strip n (a, r)) : b = a := by
  have h' := (tmk_eq_iff (f := f) ⟨n, (b, r)⟩ ⟨n, (a, r)⟩).1 h
  simp only [nf, hr, ite_false] at h'
  exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 h').2)).1

theorem incl_injective (n : ℕ) : Function.Injective (incl (f := f) n) :=
  fun _ _ h => strip_inj_of_ne_one zero_ne_one h

theorem strip_inj_same {n : ℕ} {a b : X n} {r s : I}
    (h : strip (f := f) n (b, r) = strip n (a, s)) : r = s ∧ (r ≠ 1 → b = a) ∧ f n b = f n a := by
  have hh := congrArg height h
  simp only [height_strip, add_right_inj] at hh
  have hrs : r = s := Subtype.ext hh
  subst hrs
  refine ⟨rfl, fun hr => strip_inj_of_ne_one hr h, ?_⟩
  by_cases hr : r = 1
  · subst hr
    rw [strip_one, strip_one] at h
    exact incl_injective _ h
  · rw [strip_inj_of_ne_one hr h]

theorem strip_eq_strip_succ {n : ℕ} {b : X n} {a : X (n + 1)} {r s : I}
    (h : strip (f := f) n (b, r) = strip (n + 1) (a, s)) : r = 1 ∧ s = 0 ∧ f n b = a := by
  have hh := congrArg height h
  simp only [height_strip, Nat.cast_succ] at hh
  have hr1 : r = 1 := by
    apply Subtype.ext
    rw [Set.Icc.coe_one]
    linarith [r.2.2, s.2.1]
  have hs0 : s = 0 := by
    apply Subtype.ext
    rw [Set.Icc.coe_zero]
    linarith [r.2.2, s.2.1]
  subst hr1 hs0
  rw [strip_one] at h
  exact ⟨rfl, rfl, incl_injective _ h⟩

theorem index_cases {k n : ℕ} {p : X k × I} {q : X n × I} (h : strip (f := f) k p = strip n q) :
    k = n ∨ k = n + 1 ∨ n = k + 1 := by
  obtain ⟨a, r⟩ := p
  obtain ⟨b, s⟩ := q
  have hh := congrArg height h
  simp only [height_strip] at hh
  have h1 : (k : ℝ) ≤ n + 1 := by linarith [r.2.1, s.2.2]
  have h2 : (n : ℝ) ≤ k + 1 := by linarith [r.2.2, s.2.1]
  have h1' : k ≤ n + 1 := by exact_mod_cast h1
  have h2' : n ≤ k + 1 := by exact_mod_cast h2
  omega

theorem index_of_incl_eq {k n : ℕ} {a : X k} {b : X n} (h : incl (f := f) k a = incl n b) :
    k = n := by
  have hh := congrArg height h
  rw [height_incl, height_incl] at hh
  exact_mod_cast hh

theorem exists_strip_lt_one (t : Tel X f) : ∃ n a, ∃ s : I, (s : ℝ) < 1 ∧ strip n (a, s) = t := by
  induction t using Quot.ind with
  | mk p =>
    obtain ⟨n, a, s⟩ := p
    by_cases hs : s = 1
    · subst hs
      exact ⟨n + 1, f n a, 0, by simp, (strip_one n a).symm⟩
    · exact ⟨n, a, s, lt_of_le_of_ne s.2.2 fun h => hs (Subtype.ext h), rfl⟩

theorem isOpen_iff_strip (W : Set (Tel X f)) : IsOpen W ↔ ∀ k, IsOpen (strip (f := f) k ⁻¹' W) := by
  rw [← isQuotientMap_tmk.isOpen_preimage, isOpen_sigma_iff]
  rfl

theorem isClosed_iff_strip (W : Set (Tel X f)) :
    IsClosed W ↔ ∀ k, IsClosed (strip (f := f) k ⁻¹' W) := by
  rw [← isQuotientMap_tmk.isClosed_preimage, isClosed_sigma_iff]
  rfl

end Points

/-! ### Hausdorffness -/

section Hausdorff

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] {f : ∀ n, C(X n, X (n + 1))}

variable (f) in
/-- The open band `vₙ(U × (0,1))`. -/
def Band (n : ℕ) (U : Set (X n)) : Set (Tel X f) :=
  {t | ∃ u ∈ U, ∃ r : I, 0 < (r : ℝ) ∧ (r : ℝ) < 1 ∧ strip (f := f) n (u, r) = t}

theorem strip_mem_band_iff {n : ℕ} {U : Set (X n)} {b : X n} {r : I} :
    strip n (b, r) ∈ Band f n U ↔ b ∈ U ∧ 0 < (r : ℝ) ∧ (r : ℝ) < 1 := by
  constructor
  · rintro ⟨u, hu, r', h0, h1, h⟩
    obtain ⟨rfl, hb, -⟩ := strip_inj_same h
    rw [← hb (fun h => by simp [h] at h1)]
    exact ⟨hu, h0, h1⟩
  · rintro ⟨hb, h0, h1⟩
    exact ⟨b, hb, r, h0, h1, rfl⟩

theorem strip_notMem_band {k n : ℕ} (hk : k ≠ n) {U : Set (X n)} {b : X k} {r : I} :
    strip k (b, r) ∉ Band f n U := by
  rintro ⟨u, hu, r', h0, h1, h⟩
  rcases index_cases h with h' | h' | h'
  · exact hk h'.symm
  · subst h'
    have := (strip_eq_strip_succ h.symm).2.1
    rw [this, Set.Icc.coe_zero] at h0
    exact lt_irrefl _ h0
  · subst h'
    have := (strip_eq_strip_succ h).1
    rw [this, Set.Icc.coe_one] at h1
    exact lt_irrefl _ h1

theorem isOpen_band {n : ℕ} {U : Set (X n)} (hU : IsOpen U) : IsOpen (Band f n U) := by
  rw [isOpen_iff_strip]
  intro k
  by_cases hk : k = n
  · subst hk
    have : strip (f := f) k ⁻¹' Band f k U = {p | p.1 ∈ U ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
      ext ⟨b, r⟩
      exact strip_mem_band_iff
    rw [this]
    exact (hU.preimage continuous_fst).inter
      ((isOpen_lt (continuous_const (y := (0 : ℝ)))
        (continuous_subtype_val.comp continuous_snd)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
  · have : strip (f := f) k ⁻¹' Band f n U = ∅ := by
      ext ⟨b, r⟩
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      exact strip_notMem_band hk
    rw [this]
    exact isOpen_empty

theorem disjoint_band {n : ℕ} {U U' : Set (X n)} (h : Disjoint U U') :
    Disjoint (Band f n U) (Band f n U') := by
  rw [disjoint_left]
  rintro _ ⟨u, hu, r, -, -, rfl⟩ h'
  exact disjoint_left.1 h hu (strip_mem_band_iff.1 h').1

variable (f) in
/-- The open neighbourhood of `iₙ(U)`: `vₙ(U × [0, 1/2)) ∪ vₙ₋₁(uₙ₋₁⁻¹ U × (1/2, 1])`. -/
def Nbhd (n : ℕ) (U : Set (X n)) : Set (Tel X f) :=
  {t | ∃ u ∈ U, ∃ r : I, (r : ℝ) < 1 / 2 ∧ strip (f := f) n (u, r) = t} ∪
    {t | ∃ k b, (∃ u ∈ U, incl (f := f) (k + 1) (f k b) = incl n u) ∧
      ∃ r : I, 1 / 2 < (r : ℝ) ∧ strip (f := f) k (b, r) = t}

theorem strip_mem_nbhd_self_iff {n : ℕ} {U : Set (X n)} {c : X n} {r : I} :
    strip n (c, r) ∈ Nbhd f n U ↔ c ∈ U ∧ (r : ℝ) < 1 / 2 := by
  constructor
  · rintro (⟨u, hu, r', hr', h⟩ | ⟨k, b, ⟨u, hu, hk⟩, r', hr', h⟩)
    · obtain ⟨rfl, hb, -⟩ := strip_inj_same h
      rw [← hb (fun h => by simp [h] at hr'; linarith)]
      exact ⟨hu, hr'⟩
    · obtain rfl := index_of_incl_eq hk
      have hfu := incl_injective _ hk
      obtain ⟨-, rfl, hfc⟩ := strip_eq_strip_succ h
      rw [← hfc, hfu]
      exact ⟨hu, by simp⟩
  · rintro ⟨hc, hr⟩
    exact Or.inl ⟨c, hc, r, hr, rfl⟩

theorem strip_mem_nbhd_pred_iff {k : ℕ} {U : Set (X (k + 1))} {c : X k} {r : I} :
    strip k (c, r) ∈ Nbhd f (k + 1) U ↔ f k c ∈ U ∧ 1 / 2 < (r : ℝ) := by
  constructor
  · rintro (⟨u, hu, r', hr', h⟩ | ⟨k', b, ⟨u, hu, hk⟩, r', hr', h⟩)
    · obtain ⟨rfl, -, hfc⟩ := strip_eq_strip_succ h.symm
      rw [hfc]
      exact ⟨hu, by simp; norm_num⟩
    · obtain rfl : k' = k := by have := index_of_incl_eq hk; omega
      have hfu := incl_injective _ hk
      obtain ⟨rfl, -, hfc⟩ := strip_inj_same h
      rw [← hfc, hfu]
      exact ⟨hu, hr'⟩
  · rintro ⟨hc, hr⟩
    exact Or.inr ⟨k, c, ⟨f k c, hc, rfl⟩, r, hr, rfl⟩

theorem strip_notMem_nbhd {k n : ℕ} (hk : k ≠ n) (hk' : k + 1 ≠ n) {U : Set (X n)} {c : X k}
    {r : I} : strip k (c, r) ∉ Nbhd f n U := by
  rintro (⟨u, hu, r', hr', h⟩ | ⟨k', b, ⟨u, hu, hkk⟩, r', hr', h⟩)
  · rcases index_cases h with h' | h' | h'
    · exact hk h'.symm
    · exact hk' h'.symm
    · subst h'
      have := (strip_eq_strip_succ h).1
      rw [this, Set.Icc.coe_one] at hr'
      linarith
  · have hn := index_of_incl_eq hkk
    rcases index_cases h with h' | h' | h'
    · exact hk' (h' ▸ hn)
    · subst h'
      have := (strip_eq_strip_succ h.symm).2.1
      rw [this, Set.Icc.coe_zero] at hr'
      linarith
    · exact hk (h'.trans hn)

theorem isOpen_nbhd {n : ℕ} {U : Set (X n)} (hU : IsOpen U) : IsOpen (Nbhd f n U) := by
  rw [isOpen_iff_strip]
  intro k
  by_cases hk : k = n
  · subst hk
    have : strip (f := f) k ⁻¹' Nbhd f k U = {p | p.1 ∈ U ∧ (p.2 : ℝ) < 1 / 2} := by
      ext ⟨b, r⟩
      exact strip_mem_nbhd_self_iff
    rw [this]
    exact (hU.preimage continuous_fst).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  by_cases hk' : k + 1 = n
  · subst hk'
    have : strip (f := f) k ⁻¹' Nbhd f (k + 1) U = {p | f k p.1 ∈ U ∧ 1 / 2 < (p.2 : ℝ)} := by
      ext ⟨b, r⟩
      exact strip_mem_nbhd_pred_iff
    rw [this]
    exact (hU.preimage ((f k).continuous.comp continuous_fst)).inter
      (isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) (continuous_subtype_val.comp continuous_snd))
  · have : strip (f := f) k ⁻¹' Nbhd f n U = ∅ := by
      ext ⟨b, r⟩
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      exact strip_notMem_nbhd hk hk'
    rw [this]
    exact isOpen_empty

theorem disjoint_nbhd {n : ℕ} {U U' : Set (X n)} (h : Disjoint U U') :
    Disjoint (Nbhd f n U) (Nbhd f n U') := by
  rw [disjoint_left]
  intro t h1 h2
  obtain ⟨k, c, r, -, rfl⟩ := exists_strip_lt_one t
  by_cases hk : k = n
  · subst hk
    exact disjoint_left.1 h (strip_mem_nbhd_self_iff.1 h1).1 (strip_mem_nbhd_self_iff.1 h2).1
  by_cases hk' : k + 1 = n
  · subst hk'
    exact disjoint_left.1 h (strip_mem_nbhd_pred_iff.1 h1).1 (strip_mem_nbhd_pred_iff.1 h2).1
  · exact strip_notMem_nbhd hk hk' h1

/-- **The ordinary telescope of Hausdorff spaces is Hausdorff.** -/
instance instT2SpaceTel [∀ n, T2Space (X n)] : T2Space (Tel X f) := by
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨n, a, s, hs, rfl⟩ := exists_strip_lt_one p
  obtain ⟨m, a', s', hs', rfl⟩ := exists_strip_lt_one q
  by_cases hh : (n : ℝ) + s = m + s'
  · have h1 : (n : ℝ) < m + 1 := by linarith [s.2.1]
    have h2 : (m : ℝ) < n + 1 := by linarith [s'.2.1]
    have h1' : n < m + 1 := by exact_mod_cast h1
    have h2' : m < n + 1 := by exact_mod_cast h2
    obtain rfl : n = m := by omega
    obtain rfl : s = s' := Subtype.ext (by linarith)
    have ha : a ≠ a' := fun h => hpq (h ▸ rfl)
    obtain ⟨U, U', hU, hU', haU, haU', hUU'⟩ := t2_separation ha
    by_cases s0 : (s : ℝ) = 0
    · refine ⟨Nbhd f n U, Nbhd f n U', isOpen_nbhd hU, isOpen_nbhd hU',
        strip_mem_nbhd_self_iff.2 ⟨haU, by linarith⟩, strip_mem_nbhd_self_iff.2 ⟨haU', by linarith⟩,
        disjoint_nbhd hUU'⟩
    · have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm s0)
      exact ⟨Band f n U, Band f n U', isOpen_band hU, isOpen_band hU',
        strip_mem_band_iff.2 ⟨haU, hs0, hs⟩, strip_mem_band_iff.2 ⟨haU', hs0, hs⟩,
        disjoint_band hUU'⟩
  · obtain ⟨V, V', hV, hV', hpV, hqV, hVV'⟩ := t2_separation hh
    exact ⟨height ⁻¹' V, height ⁻¹' V', hV.preimage height.continuous,
      hV'.preimage height.continuous, hpV, hqV, hVV'.preimage _⟩

end Hausdorff

/-! ### The CW structure -/

section CW

open StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.CWHEP.ZeroCell RelCWComplex

theorem strip_eq_of_lt_one {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)]
    {f : ∀ n, C(X n, X (n + 1))} {n : ℕ} {p p' : X n × I} (hp : (p.2 : ℝ) < 1)
    (h : strip (f := f) n p = strip n p') : p = p' := by
  obtain ⟨b, r⟩ := p
  obtain ⟨a, s⟩ := p'
  obtain ⟨rfl, hb, -⟩ := strip_inj_same h
  rw [hb (fun h => by simp [h] at hp)]

theorem index_eq_of_lt_one {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)]
    {f : ∀ n, C(X n, X (n + 1))} {k n : ℕ} {p : X k × I} {q : X n × I} (hp : (p.2 : ℝ) < 1)
    (hq : (q.2 : ℝ) < 1) (h : strip (f := f) k p = strip n q) : k = n := by
  obtain ⟨b, r⟩ := p
  obtain ⟨a, s⟩ := q
  rcases index_cases h with h' | h' | h'
  · exact h'
  · subst h'
    have := (strip_eq_strip_succ h.symm).1
    rw [this, Set.Icc.coe_one] at hq
    exact absurd hq (lt_irrefl _)
  · subst h'
    have := (strip_eq_strip_succ h).1
    rw [this, Set.Icc.coe_one] at hp
    exact absurd hp (lt_irrefl _)

variable {Z : ℕ → Type u} [∀ n, TopologicalSpace (Z n)] [∀ n, T2Space (Z n)]
  [∀ n, CWComplex (univ : Set (Z n))] {f : ∀ n, C(Z n, Z (n + 1))}

variable (Z) in
/-- The `m`-cells of the telescope: for each height `n`, the vertex copies of the `m`-cells of
`Zₙ` and the vertical cells over the `(m - 1)`-cells of `Zₙ`. -/
abbrev TelCell (m : ℕ) : Type u :=
  Σ n : ℕ, (RelCWComplex.cell (univ : Set (Z n)) m ⊕ EdgeCell (univ : Set (Z n)) m)

/-- The product cell of `Zₙ × I` underlying a telescope cell: `e × {0}` or `e × (0,1)`. -/
def pc {m : ℕ} : (c : TelCell Z m) → ProdCell (univ : Set (Z c.1)) m
  | ⟨_, .inl j⟩ => .inl (j, false)
  | ⟨_, .inr e⟩ => .inr e

variable (f) in
/-- The characteristic map of a telescope cell: `vₙ ∘ χ`, for the product-cell map `χ`. -/
def telFun (m : ℕ) (c : TelCell Z m) : (Fin m → ℝ) → Tel Z f :=
  fun y => strip c.1 (prodMap (univ : Set (Z c.1)) m (pc c) y)

omit [∀ n, T2Space (Z n)] in
theorem telFun_vertex (m n : ℕ) (j : RelCWComplex.cell (univ : Set (Z n)) m) (y : Fin m → ℝ) :
    telFun f m ⟨n, .inl j⟩ y = incl n (RelCWComplex.map m j y) := rfl

omit [∀ n, T2Space (Z n)] in
theorem telFun_edge (d n : ℕ) (j : RelCWComplex.cell (univ : Set (Z n)) d) (y : Fin (d + 1) → ℝ) :
    telFun f (d + 1) ⟨n, .inr j⟩ y = strip n (RelCWComplex.map d j (Fin.tail y), toI (y 0)) := rfl

omit [∀ n, T2Space (Z n)] in
theorem telFun_edge_image (d n : ℕ) (j : RelCWComplex.cell (univ : Set (Z n)) d) :
    telFun f (d + 1) ⟨n, .inr j⟩ '' closedBall 0 1 =
      strip n '' (RelCWComplex.closedCell d j ×ˢ (univ : Set I)) := by
  change (strip n ∘ edgeMap d j) '' _ = _
  rw [image_comp, edgeMap_image_closedBall]

theorem prodMap_source (n m : ℕ) (q : ProdCell (univ : Set (Z n)) m) :
    (prodMap (univ : Set (Z n)) m q).source = ball 0 1 :=
  RelCWComplex.source_eq (C := (univ : Set (Z n)) ×ˢ (univ : Set I)) m q

omit [∀ n, T2Space (Z n)] in
theorem snd_lt_one {m : ℕ} (c : TelCell Z m) {y : Fin m → ℝ} (hy : y ∈ ball (0 : Fin m → ℝ) 1) :
    ((prodMap (univ : Set (Z c.1)) m (pc c) y).2 : ℝ) < 1 := by
  have h := (prodMap_image_ball (pc c)) ▸ (mem_image_of_mem _ hy)
  have h2 := h.2
  match m, c with
  | m, ⟨n, .inl j⟩ =>
    change _ ∈ ({endpt false} : Set I) at h2
    rw [mem_singleton_iff.1 h2]
    change ((0 : I) : ℝ) < 1
    simp
  | 0, ⟨n, .inr e⟩ => exact PEmpty.elim (e : PEmpty)
  | d + 1, ⟨n, .inr e⟩ =>
    change _ ∈ openI at h2
    exact h2.2

theorem telFun_injOn (m : ℕ) (c : TelCell Z m) : InjOn (telFun f m c) (ball 0 1) := by
  intro y hy y' hy' h
  have := strip_eq_of_lt_one (snd_lt_one c hy) h
  exact (prodMap _ m (pc c)).injOn (by rw [prodMap_source]; exact hy)
    (by rw [prodMap_source]; exact hy') this

variable (f) in
/-- The characteristic maps of the telescope cells, as partial equivalences. -/
def telMap (m : ℕ) (c : TelCell Z m) : PartialEquiv (Fin m → ℝ) (Tel Z f) :=
  cellPE (telFun f m c) (telFun_injOn m c)

theorem coe_telMap (m : ℕ) (c : TelCell Z m) : ⇑(telMap f m c) = telFun f m c := rfl

omit [∀ n, T2Space (Z n)] in
theorem telFun_continuousOn (m : ℕ) (c : TelCell Z m) :
    ContinuousOn (telFun f m c) (closedBall 0 1) :=
  (strip c.1).continuous.comp_continuousOn (prodMap_continuousOn m (pc c))

theorem telMap_continuousOn_symm (m : ℕ) (c : TelCell Z m) :
    ContinuousOn (telMap f m c).symm (telMap f m c).target := by
  refine continuousOn_cellPE_symm (telFun_injOn m c) (telFun_continuousOn m c) ?_
  rw [disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
  have hp := strip_eq_of_lt_one (snd_lt_one c hy) h.symm
  exact disjoint_left.1 (cw_open_disjoint_frontier (instCWComplexProd (univ : Set (Z c.1))) m (pc c))
    ⟨y, hy, rfl⟩ ⟨y', hy', hp.symm⟩

omit [∀ n, T2Space (Z n)] in
theorem pc_sigma_inj {n m m' : ℕ}
    (c : RelCWComplex.cell (univ : Set (Z n)) m ⊕ EdgeCell (univ : Set (Z n)) m)
    (c' : RelCWComplex.cell (univ : Set (Z n)) m' ⊕ EdgeCell (univ : Set (Z n)) m')
    (h : (⟨m, pc (Z := Z) ⟨n, c⟩⟩ : Σ k, ProdCell (univ : Set (Z n)) k) = ⟨m', pc ⟨n, c'⟩⟩) :
    (⟨m, ⟨n, c⟩⟩ : Σ k, TelCell Z k) = ⟨m', ⟨n, c'⟩⟩ := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  have h := eq_of_heq h
  rcases c with j | e <;> rcases c' with j' | e' <;> simp only [pc, Sum.inl.injEq, Prod.mk.injEq,
    reduceCtorEq, and_true, Sum.inr.injEq] at h
  · rw [h]
  · rw [h]

theorem tel_pairwiseDisjoint : (univ : Set (Σ m, TelCell Z m)).PairwiseDisjoint
    (fun c => telMap f c.1 c.2 '' ball 0 1) := by
  rintro ⟨m, n, c⟩ - ⟨m', n', c'⟩ - hne
  rw [Function.onFun, disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
  have hlt := snd_lt_one (Z := Z) ⟨n, c⟩ hy
  have hlt' := snd_lt_one (Z := Z) ⟨n', c'⟩ hy'
  obtain rfl : n' = n := index_eq_of_lt_one hlt' hlt h
  have hp := strip_eq_of_lt_one hlt' h
  refine hne (pc_sigma_inj c c' ?_)
  by_contra hne'
  exact disjoint_left.1 (prodMap_pairwiseDisjoint (A := univ) (mem_univ _)
    (mem_univ _) hne') ⟨y, hy, rfl⟩ ⟨y', hy', hp⟩

variable (hf : ∀ n (k : ℕ) (x : Z n), x ∈ (skeletonLT (univ : Set (Z n)) k : Set (Z n)) →
    f n x ∈ (skeletonLT (univ : Set (Z (n + 1))) k : Set (Z (n + 1))))

include hf in
theorem exists_cover (n m' : ℕ) (q : ProdCell (univ : Set (Z n)) m') :
    ∃ T : Set (Σ k, TelCell Z k), T.Finite ∧ (∀ c ∈ T, c.1 ≤ m') ∧
      strip (f := f) n '' (prodMap (univ : Set (Z n)) m' q '' closedBall 0 1) ⊆
        ⋃ c ∈ T, telFun f c.1 c.2 '' closedBall 0 1 := by
  match m', q with
  | m', .inl (j, false) =>
    refine ⟨{⟨m', ⟨n, .inl j⟩⟩}, finite_singleton _, by simp, ?_⟩
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact mem_biUnion (mem_singleton _) ⟨y, hy, rfl⟩
  | m', .inl (j, true) =>
    set K := f n '' RelCWComplex.closedCell m' j
    have hK : IsCompact K := RelCWComplex.isCompact_closedCell.image (f n).continuous
    refine ⟨(fun p : Σ k, RelCWComplex.cell (univ : Set (Z (n + 1))) k =>
        (⟨p.1, ⟨n + 1, .inl p.2⟩⟩ : Σ k, TelCell Z k)) ''
        (cellsMeeting (univ : Set (Z (n + 1))) K ∩ {p | p.1 < m' + 1}),
      ((finite_cellsMeeting_of_isCompact hK).subset inter_subset_left).image _, ?_, ?_⟩
    · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      exact Nat.lt_succ_iff.1 hp
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hx : RelCWComplex.map m' j y ∈ RelCWComplex.closedCell m' j := ⟨y, hy, rfl⟩
      have hsk := hf n (m' + 1) _ (by
        rw [Nat.cast_succ]
        exact RelCWComplex.closedCell_subset_skeletonLT m' j hx)
      obtain ⟨k, hk, i, hi⟩ := CWComplex.mem_skeletonLT_iff.1 hsk
      obtain ⟨y', hy', hy'x⟩ := RelCWComplex.openCell_subset_closedCell k i hi
      refine mem_biUnion ⟨⟨k, i⟩, ⟨⟨_, ⟨_, hx, rfl⟩, hi⟩, by exact_mod_cast hk⟩, rfl⟩ ⟨y', hy', ?_⟩
      change incl (n + 1) (RelCWComplex.map k i y') = strip n (RelCWComplex.map m' j y, endpt true)
      rw [hy'x]
      exact (strip_one n _).symm
  | 0, .inr e => exact PEmpty.elim (e : PEmpty)
  | d + 1, .inr e =>
    refine ⟨{⟨d + 1, ⟨n, .inr e⟩⟩}, finite_singleton _, by simp, ?_⟩
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact mem_biUnion (mem_singleton _) ⟨y, hy, rfl⟩

include hf in
theorem tel_mapsTo (m : ℕ) (c : TelCell Z m) : ∃ J' : Π k, Finset (TelCell Z k),
    MapsTo (telMap f m c) (sphere 0 1) (⋃ (k < m) (j ∈ J' k), telMap f k j '' closedBall 0 1) := by
  classical
  simp_rw [mapsTo_iff_image_subset]
  obtain ⟨J, hJ⟩ := prodMap_mapsTo (A := (univ : Set (Z c.1))) m (pc c)
  choose T hTf hTle hT using fun (q : Σ k, ProdCell (univ : Set (Z c.1)) k) =>
    exists_cover hf c.1 q.1 q.2
  let 𝒥 : Set (Σ k, ProdCell (univ : Set (Z c.1)) k) := ((Finset.range m).sigma J : Finset _)
  refine exists_finset_of_finite (fun k (j : TelCell Z k) => telMap f k j '' closedBall 0 1) m
    (⋃ q ∈ 𝒥, T q) ((Finset.finite_toSet _).biUnion fun q _ => hTf q) ?_ ?_
  · intro c' hc'
    obtain ⟨q, hq, hc'q⟩ := mem_iUnion₂.1 hc'
    have h1 := hTle q c' hc'q
    have h2 := Finset.mem_range.1 (Finset.mem_sigma.1 hq).1
    omega
  · rintro _ ⟨y, hy, rfl⟩
    have := hJ hy
    simp only [mem_iUnion, exists_prop] at this
    obtain ⟨k, hk, q, hq, hyq⟩ := this
    obtain ⟨c', hc', hc'y⟩ := mem_iUnion₂.1 (hT ⟨k, q⟩ ⟨_, hyq, rfl⟩)
    exact mem_iUnion₂.2 ⟨c', mem_iUnion₂.2 ⟨⟨k, q⟩, by simp [𝒥, hk, hq], hc'⟩, hc'y⟩

theorem tel_closed (A : Set (Tel Z f)) (_ : A ⊆ univ)
    (h : ∀ m (c : TelCell Z m), IsClosed (A ∩ telMap f m c '' closedBall 0 1)) : IsClosed A := by
  rw [isClosed_iff_strip]
  intro n
  refine isClosed_of_inter_closedCell_prod (A := (univ : Set (Z n)))
    (fun p _ => ⟨mem_univ _, mem_univ _⟩) fun d j => ?_
  set K := RelCWComplex.closedCell (C := (univ : Set (Z n))) d j ×ˢ (univ : Set I)
  have : strip (f := f) n ⁻¹' A ∩ K = K ∩ strip n ⁻¹' (A ∩ strip n '' K) := by
    ext p
    constructor
    · rintro ⟨hA, hp⟩
      exact ⟨hp, hA, p, hp, rfl⟩
    · rintro ⟨hp, hA, -⟩
      exact ⟨hA, hp⟩
  rw [this]
  refine (RelCWComplex.isClosed_closedCell.prod isClosed_univ).inter ?_
  have := h (d + 1) ⟨n, .inr j⟩
  rw [coe_telMap, telFun_edge_image] at this
  exact this.preimage (strip n).continuous

theorem tel_union :
    ⋃ (m : ℕ) (c : TelCell Z m), telMap f m c '' closedBall 0 1 = (univ : Set (Tel Z f)) := by
  refine eq_univ_of_forall fun t => ?_
  induction t using Quot.ind with
  | mk p =>
    obtain ⟨n, a, s⟩ := p
    have ha : a ∈ ⋃ (d : ℕ) (j : RelCWComplex.cell (univ : Set (Z n)) d),
        RelCWComplex.closedCell d j := by
      rw [CWComplex.union (C := (univ : Set (Z n)))]
      exact mem_univ a
    obtain ⟨d, j, ha⟩ := mem_iUnion₂.1 ha
    refine mem_iUnion₂.2 ⟨d + 1, ⟨n, .inr j⟩, ?_⟩
    rw [coe_telMap, telFun_edge_image]
    exact ⟨(a, s), ⟨ha, mem_univ _⟩, rfl⟩

include hf in
/-- **The CW structure of the telescope of cellular maps.** For Hausdorff CW complexes `Zₙ`
(classical CW structures on `univ`, arbitrarily many cells) and cellular maps `fₙ`, the telescope
`T(Z)` is a CW complex (on `univ`, in the Hausdorff space `T(Z)`): the cells are the vertex copies
`iₙ(e)` of the cells of `Zₙ` and the vertical cells `vₙ(e × (0,1))`, one of dimension `d + 1`
for each `d`-cell `e` of `Zₙ`. -/
@[instance_reducible]
def telCW : CWComplex (univ : Set (Tel Z f)) where
  cell := TelCell Z
  map := telMap f
  source_eq _ _ := rfl
  continuousOn := telFun_continuousOn
  continuousOn_symm := telMap_continuousOn_symm
  pairwiseDisjoint' := tel_pairwiseDisjoint
  mapsTo' := tel_mapsTo hf
  closed' := tel_closed
  union' := tel_union

theorem telCW_cell (m : ℕ) : (telCW hf).cell m = TelCell Z m := rfl

theorem telCW_map_vertex (m n : ℕ) (j : RelCWComplex.cell (univ : Set (Z n)) m)
    (y : Fin m → ℝ) : (telCW hf).map m ⟨n, .inl j⟩ y = incl n (RelCWComplex.map m j y) := rfl

theorem telCW_map_edge (d n : ℕ) (j : RelCWComplex.cell (univ : Set (Z n)) d)
    (y : Fin (d + 1) → ℝ) : (telCW hf).map (d + 1) ⟨n, .inr j⟩ y =
      strip n (RelCWComplex.map d j (Fin.tail y), toI (y 0)) := rfl

/-- The vertex copy `iₙ(v)` of a `0`-cell `v` of `Zₙ` is a `0`-cell of the telescope. -/
theorem telCW_incl_isVertex {n : ℕ} {z : Z n}
    (hz : ∃ j : RelCWComplex.cell (univ : Set (Z n)) 0, RelCWComplex.map 0 j ![] = z) :
    ∃ c : (telCW hf).cell 0, (telCW hf).map 0 c ![] = incl n z := by
  obtain ⟨j, hj⟩ := hz
  exact ⟨⟨n, .inl j⟩, by rw [telCW_map_vertex, hj]⟩

/-- The height-zero basepoint
`i₀(z₀)` of the telescope of cellular maps is a `0`-cell of `telCW` when `z₀` is a vertex. -/
theorem telCW_basepoint_isVertex {z₀ : Z 0}
    (hz : ∃ j : RelCWComplex.cell (univ : Set (Z 0)) 0, RelCWComplex.map 0 j ![] = z₀) :
    ∃ c : (telCW hf).cell 0, (telCW hf).map 0 c ![] = basepoint (f := f) z₀ :=
  telCW_incl_isVertex hf hz

end CW

/-! ### Telescopes of spaces of pointed CW type -/

section General

open StableAdams.ArithmeticFractureSquare.CWHEP RelCWComplex

/-- Cellular approximation for maps between CW complexes structured on `univ`: every map is
homotopic to a cellular one. -/
theorem exists_cellular_homotopic {A B : Type u} [TopologicalSpace A] [T2Space A]
    [CWComplex (univ : Set A)] [TopologicalSpace B] [T2Space B] [CWComplex (univ : Set B)]
    (φ : C(A, B)) :
    ∃ ψ : C(A, B), (∀ (k : ℕ) (a : A), a ∈ (skeletonLT (univ : Set A) k : Set A) →
      ψ a ∈ (skeletonLT (univ : Set B) k : Set B)) ∧ ψ.Homotopic φ := by
  let U : C(A, (univ : Set A)) := ⟨fun a => ⟨a, trivial⟩, continuous_id.subtype_mk _⟩
  let V : C((univ : Set B), B) := ⟨Subtype.val, continuous_subtype_val⟩
  let V' : C(B, (univ : Set B)) := ⟨fun a => ⟨a, trivial⟩, continuous_id.subtype_mk _⟩
  let U' : C((univ : Set A), A) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨g, hg, ⟨H⟩⟩ := cellular_approximation_cw (C := (univ : Set A)) (C' := (univ : Set B))
    ((V'.comp φ).comp U')
  refine ⟨V.comp (g.comp U), fun k a ha => hg k ⟨a, trivial⟩ ha, ?_⟩
  have h := (ContinuousMap.Homotopic.refl V).comp (ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.symm ⟨H⟩) (ContinuousMap.Homotopic.refl U))
  convert h using 1
  ext a
  rfl

/-- If every
`(Xₙ, xₙ)` has pointed Hausdorff CW homotopy type, then the ordinary telescope `T(X)` (any
continuous structure maps `uₙ`; no well-pointedness and no basedness of the `uₙ` is used, since
the telescope basepoint is `i₀(x₀)`) is based homotopy equivalent to a Hausdorff CW complex,
structured on all of its space, whose basepoint is a `0`-cell. The model is the telescope of
cellular approximations of `eₙ₊₁ uₙ cₙ` between vertex-refined CW models `(Bₙ, bₙ)`. -/
theorem exists_vertex_model_tel {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)]
    {f : ∀ n, C(X n, X (n + 1))} {x : ∀ n, X n} (hX : ∀ n, HasPointedCWType (X n) (x n)) :
    ∃ (B : Type u) (_ : TopologicalSpace B) (_ : T2Space B) (S : CWComplex (univ : Set B))
      (c : S.cell 0), Nonempty (BasedHomotopyEquiv (Tel X f) B (basepoint (x 0)) (S.map 0 c ![])) := by
  choose B tB hT2 S b hE using hX
  let _ : ∀ n, TopologicalSpace (B n) := tB
  have _ : ∀ n, T2Space (B n) := hT2
  choose S' hS' using fun n => cw_arbitrary_point_zero_cell_refinement (S n) (mem_univ (b n))
  let _ : ∀ n, CWComplex (univ : Set (B n)) := S'
  let E : ∀ n, BasedHomotopyEquiv (X n) (B n) (x n) (b n) := fun n => (hE n).some
  let D : ∀ n, BasedHtpyEquivData (X n) (B n) (x n) (b n) :=
    fun n => BasedHomotopyEquiv.toBasedHtpyEquivData (E n)
  choose ψ hψc hψh using fun n =>
    exists_cellular_homotopic (A := B n) (B := B (n + 1))
      ((E (n + 1)).toFun.comp ((f n).comp (E n).invFun))
  have hK : ∀ n, ((ψ n).comp (E n).toFun).Homotopic ((E (n + 1)).toFun.comp (f n)) := by
    intro n
    have h1 := (hψh n).comp (ContinuousMap.Homotopic.refl (E n).toFun)
    have h2 := (ContinuousMap.Homotopic.refl ((E (n + 1)).toFun.comp (f n))).comp
      ⟨(E n).left.toHomotopy⟩
    exact h1.trans h2
  let H : ∀ n, PathFamily (X n) (B (n + 1)) (fun z => ψ n ((D n).e z))
      (fun z => (D (n + 1)).e (f n z)) := fun n =>
    { ev := ⟨fun q => (hK n).some (q.2, q.1),
        (hK n).some.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
      source := fun z => (hK n).some.apply_zero z
      target := fun z => (hK n).some.apply_one z }
  obtain ⟨j, hj⟩ := (hS' 0).1
  obtain ⟨c, hc⟩ := telCW_basepoint_isVertex (f := ψ) hψc ⟨j, hj⟩
  exact ⟨Tel B ψ, inferInstance, inferInstance, telCW hψc, c,
    ⟨hc ▸ objectwise_equivalence_telescope_comparison_of_based D H⟩⟩

/-- The ordinary telescope of
spaces of pointed Hausdorff CW homotopy type has pointed Hausdorff CW homotopy type, at its
height-zero basepoint `i₀(x₀)`. -/
theorem hasPointedCWType_tel {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)]
    {f : ∀ n, C(X n, X (n + 1))} {x : ∀ n, X n} (hX : ∀ n, HasPointedCWType (X n) (x n)) :
    HasPointedCWType (Tel X f) (basepoint (x 0)) := by
  obtain ⟨B, tB, hB, S, c, he⟩ := exists_vertex_model_tel (f := f) hX
  exact ⟨B, tB, hB, S, _, he⟩

end General

end StableAdams.ArithmeticFractureSquare.Telescope
