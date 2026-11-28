module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PrismRetraction
public import StableAdams.Topology.Homotopy.SerreFibration.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.SerreFibration.Locality
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Attaching a trivialized cell preserves the Serre property

Pure point-set topology behind theorem. Let `q : E → B` (with `B` Hausdorff), let
`A ⊆ B` be closed and let `χ : Δⁿ → B` be a "cell": `B = A ∪ χ(Δⁿ)`, `χ(∂Δⁿ) ⊆ A`,
`χ(int Δⁿ) ∩ A = ∅`, `χ` injective on the interior. Suppose `q` is trivialized over the cell by
`Ψ : F × Δⁿ → E` (continuous along compact Hausdorff tests, `q Ψ(f, z) = χ z`, `Ψ(·, z)`
injective, and compatible pairs `(a, b)` from compact Hausdorff test spaces factor continuously
through `Ψ`). If `q` solves all cube lifting problems
over `A`, then `q` is a Serre fibration (`CellHyp.isSerre`).

Proof: cover `B` by `V = Aᶜ` (the open cell, where `q` is a product) and `U = B \ χ(K)` with `K`
a compact neighbourhood of the barycenter; over `U` the radial projection away from the
barycenter retracts the problem into `A`, where it is solved and then pushed back along the
trivialization. Continuity of the piecewise-defined maps is checked on the compact "fibre sets"
`{(z, y) | χ z = h y}` (`continuousOn_of_fibre`, `exists_glue_cell`).
-/

open scoped unitInterval Topology
open Set

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.Serre

namespace QuillenCell

open StableAdams.GammaSpaceHomotopyTheory.CellRetract

/-- The topological `n`-simplex. -/
abbrev Δs (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

variable {n : ℕ}

/-- Boundary points of the topological simplex. -/
def IsBd (z : Δs n) : Prop := ∃ i, (z : Fin (n + 1) → ℝ) i = 0

lemma isBd_or_pos (z : Δs n) : IsBd z ∨ ∀ i, 0 < (z : Fin (n + 1) → ℝ) i := by
  by_cases h : ∀ i, 0 < (z : Fin (n + 1) → ℝ) i
  · exact Or.inr h
  · left
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, le_antisymm hi (z.2.1 i)⟩

/-! ### The radial projection away from the barycenter -/

/-- The radial coefficient `1 / max(gauge, 1/2)`. -/
def rcoef (z : Δs n) : ℝ := 1 / max (CellRetract.gauge n z.1) (1 / 2)

lemma max_pos' (z : Δs n) : 0 < max (CellRetract.gauge n z.1) (1 / 2) :=
  lt_of_lt_of_le (by norm_num) (le_max_right _ _)

lemma rcoef_nonneg (z : Δs n) : 0 ≤ rcoef z := (one_div_pos.2 (max_pos' z)).le

lemma rcoef_mul_le (z : Δs n) : rcoef z * CellRetract.gauge n z.1 ≤ 1 := by
  unfold rcoef
  rw [one_div_mul_eq_div, div_le_one (max_pos' z)]
  exact le_max_left _ _

lemma continuous_rcoef : Continuous (rcoef (n := n)) := by
  unfold rcoef
  refine Continuous.div continuous_const ?_ fun z => (max_pos' z).ne'
  exact ((continuous_gauge n).comp continuous_subtype_val).max continuous_const

/-- The radial projection (onto the boundary, away from a neighbourhood of the barycenter). -/
def ρ (z : Δs n) : Δs n := ⟨bc n (rcoef z) z.1, bc_mem _ (rcoef_nonneg z) z.2 (rcoef_mul_le z)⟩

lemma continuous_ρ : Continuous (ρ (n := n)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  unfold bc
  have h1 := continuous_rcoef (n := n)
  have h2 : Continuous fun z : Δs n => (z : Fin (n + 1) → ℝ) i :=
    (continuous_apply i).comp continuous_subtype_val
  exact ((continuous_const.sub h1).div_const _).add (h1.mul h2)

lemma ρ_isBd {z : Δs n} (hz : 1 / 2 ≤ CellRetract.gauge n z.1) : IsBd (ρ z) := by
  have hr : rcoef z = 1 / CellRetract.gauge n z.1 := by unfold rcoef; rw [max_eq_left hz]
  have hg : CellRetract.gauge n z.1 ≠ 0 := by linarith
  obtain ⟨i, hi⟩ := bc_eq_zero z.1 hg
  exact ⟨i, by change bc n (rcoef z) z.1 i = 0; rw [hr]; exact hi⟩

lemma ρ_of_isBd {z : Δs n} (hz : IsBd z) : ρ z = z := by
  obtain ⟨i, hi⟩ := hz
  have hg : CellRetract.gauge n z.1 = 1 := gauge_eq_one z.2 hi
  have hr : rcoef z = 1 := by unfold rcoef; rw [hg]; norm_num
  apply Subtype.ext
  change bc n (rcoef z) z.1 = z.1
  rw [hr, bc_one]

lemma pos_of_gauge_le {z : Δs n} (hz : CellRetract.gauge n z.1 ≤ 1 / 2) : ∀ i, 0 < (z : Fin (n + 1) → ℝ) i := by
  intro i
  have h1 : 0 < mn n z.1 := by
    unfold CellRetract.gauge at hz
    have : (0 : ℝ) < n + 1 := by positivity
    nlinarith
  exact lt_of_lt_of_le h1 (mn_le n z.1 i)

/-! ### Fibre sets and gluing -/

/-- A function whose composite with the projection of a closed `S ⊆ D × Y` (with `D` compact) is
continuous is continuous on the image of `S`. -/
theorem continuousOn_of_fibre {D Y Z : Type*} [TopologicalSpace D] [CompactSpace D]
    [TopologicalSpace Y] [TopologicalSpace Z] {S : Set (D × Y)} (hS : IsClosed S) (G : C(S, Z))
    (f : Y → Z) (hf : ∀ s : S, f s.1.2 = G s) : ContinuousOn f (Prod.snd '' S) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨Prod.snd '' (Subtype.val '' (G ⁻¹' C)), ?_, ?_⟩
  · exact isClosedMap_snd_of_compactSpace _
      (hS.isClosedMap_subtype_val _ (hC.preimage G.continuous))
  · ext y
    constructor
    · rintro ⟨hy, ⟨p, hp, rfl⟩⟩
      refine ⟨⟨p, ⟨⟨p, hp⟩, ?_, rfl⟩, rfl⟩, ⟨p, hp, rfl⟩⟩
      rw [mem_preimage, ← hf]
      exact hy
    · rintro ⟨⟨_, ⟨s, hs, rfl⟩, rfl⟩, hy⟩
      refine ⟨?_, hy⟩
      rw [mem_preimage, hf]
      exact hs

variable {B D : Type*} [TopologicalSpace B] [TopologicalSpace D]

/-- The fibre set `{(z, y) | χ z = h y}`. -/
def fibSet (χ : D → B) {Y : Type*} (h : Y → B) : Set (D × Y) := {p | χ p.1 = h p.2}

lemma isClosed_fibSet [T2Space B] (χ : C(D, B)) {Y : Type*} [TopologicalSpace Y] (h : C(Y, B)) :
    IsClosed (fibSet χ h) :=
  isClosed_eq (χ.continuous.comp continuous_fst) (h.continuous.comp continuous_snd)

lemma compactSpace_fibSet [T2Space B] [CompactSpace D] (χ : C(D, B)) {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] (h : C(Y, B)) : CompactSpace (fibSet χ h) :=
  isCompact_iff_compactSpace.1 (isClosed_fibSet χ h).isCompact

/-- Gluing a map defined over `A` (as `u`) with one defined on the fibre set (as `G`). -/
theorem exists_glue_cell [T2Space B] [CompactSpace D] {A : Set B} (hA : IsClosed A)
    (χ : C(D, B)) (hcov : ∀ b, b ∈ A ∨ b ∈ range χ) {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] (h : C(Y, B)) (u : C(Y, Z)) (G : C(fibSet χ h, Z))
    (hfib : ∀ s s' : fibSet χ h, s.1.2 = s'.1.2 → G s = G s')
    (hagree : ∀ s : fibSet χ h, h s.1.2 ∈ A → G s = u s.1.2) :
    ∃ L : C(Y, Z), (∀ y, h y ∈ A → L y = u y) ∧ ∀ s : fibSet χ h, L s.1.2 = G s := by
  classical
  let f : Y → Z := fun y =>
    if hy : ∃ z, χ z = h y then G ⟨(hy.choose, y), hy.choose_spec⟩ else u y
  have hf : ∀ s : fibSet χ h, f s.1.2 = G s := by
    intro s
    have hy : ∃ z, χ z = h s.1.2 := ⟨s.1.1, s.2⟩
    simp only [f, hy, ↓reduceDIte]
    exact hfib _ _ rfl
  have hfA : ∀ y, h y ∈ A → f y = u y := by
    intro y hy
    by_cases hz : ∃ z, χ z = h y
    · simp only [f, hz, ↓reduceDIte]
      exact hagree _ hy
    · simp only [f, hz, ↓reduceDIte]
  have h1 : ContinuousOn f (Prod.snd '' fibSet χ h) :=
    continuousOn_of_fibre (isClosed_fibSet χ h) G f hf
  have h2 : ContinuousOn f (h ⁻¹' A) :=
    u.continuous.continuousOn.congr fun y hy => hfA y hy
  have hcl1 : IsClosed (Prod.snd '' fibSet χ h) :=
    isClosedMap_snd_of_compactSpace _ (isClosed_fibSet χ h)
  have hcl2 : IsClosed (h ⁻¹' A) := hA.preimage h.continuous
  have hU : (h ⁻¹' A) ∪ (Prod.snd '' fibSet χ h) = univ := by
    ext y
    simp only [mem_union, mem_preimage, mem_univ, iff_true]
    rcases hcov (h y) with hy | ⟨z, hz⟩
    · exact Or.inl hy
    · exact Or.inr ⟨(z, y), hz, rfl⟩
  have hcont : Continuous f := by
    rw [← continuousOn_univ, ← hU]
    exact h2.union_of_isClosed h1 hcl2 hcl1
  exact ⟨⟨f, hcont⟩, hfA, hf⟩

/-! ### The cell hypotheses -/

/-- The data of a trivialized cell attached to a closed subspace `A` of the base of `q`. -/
structure CellHyp {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] (q : C(E, B))
    (A : Set B) (n : ℕ) (F : Type*) [TopologicalSpace F] where
  /-- The characteristic map of the cell. -/
  χ : C(Δs n, B)
  /-- The trivialization over the cell. -/
  Ψ : F × Δs n → E
  /-- `Ψ` is continuous along compact Hausdorff test maps. -/
  cont : ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] (c : C(T, F))
    (b : C(T, Δs n)), Continuous fun t => Ψ (c t, b t)
  isClosed : IsClosed A
  cov : ∀ b, b ∈ A ∨ b ∈ range χ
  bd : ∀ z, IsBd z → χ z ∈ A
  int : ∀ z : Δs n, (∀ i, 0 < (z : Fin (n + 1) → ℝ) i) → χ z ∉ A
  inj : ∀ z z' : Δs n, (∀ i, 0 < (z : Fin (n + 1) → ℝ) i) → χ z = χ z' → z = z'
  hover : ∀ f z, q (Ψ (f, z)) = χ z
  Ψinj : ∀ f f' z, Ψ (f, z) = Ψ (f', z) → f = f'
  lift : ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] (a : C(T, E))
    (b : C(T, Δs n)), (∀ t, q (a t) = χ (b t)) → ∃ c : C(T, F), ∀ t, Ψ (c t, b t) = a t

namespace CellHyp

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {q : C(E, B)} {A : Set B}
  (H : CellHyp q A n F)
include H

lemma isBd_of_mem {z : Δs n} (hz : H.χ z ∈ A) : IsBd z :=
  (isBd_or_pos z).resolve_right fun h => H.int z h hz

lemma eq_or_bd {z z' : Δs n} (h : H.χ z = H.χ z') : z = z' ∨ (IsBd z ∧ IsBd z') := by
  rcases isBd_or_pos z with hz | hz
  · rcases isBd_or_pos z' with hz' | hz'
    · exact Or.inr ⟨hz, hz'⟩
    · exact absurd (h ▸ H.bd z hz) (H.int z' hz')
  · exact Or.inl (H.inj z z' hz h)

/-- Two points of a fibre set over the same point either coincide or lie over the boundary. -/
lemma fib_eq_or_bd {Y : Type*} {h : Y → B} (s s' : fibSet H.χ h) (hs : s.1.2 = s'.1.2) :
    s = s' ∨ (IsBd s.1.1 ∧ IsBd s'.1.1) := by
  have e : H.χ s.1.1 = H.χ s'.1.1 := by rw [s.2, s'.2, hs]
  rcases H.eq_or_bd e with he | hb
  · exact Or.inl (Subtype.ext (Prod.ext he hs))
  · exact Or.inr hb

variable [T2Space B]

/-- Serre over the open cell. -/
theorem serreOver_compl : SerreOver q Aᶜ := by
  intro m g Hm hH h0
  have hex : ∀ y, ∃ z, H.χ z = Hm y := fun y =>
    (H.cov (Hm y)).resolve_left (hH ⟨y, rfl⟩)
  choose w hw using hex
  have huniq : ∀ s : fibSet H.χ Hm, w s.1.2 = s.1.1 := by
    intro s
    rcases H.eq_or_bd ((hw s.1.2).trans s.2.symm) with he | ⟨hb, -⟩
    · exact he
    · exact absurd (H.bd _ hb) (by rw [hw]; exact hH ⟨_, rfl⟩)
  have hwc : Continuous w := by
    have := continuousOn_of_fibre (isClosed_fibSet H.χ Hm)
      ⟨fun s => s.1.1, continuous_fst.comp continuous_subtype_val⟩ w huniq
    have himage : Prod.snd '' fibSet H.χ Hm = univ :=
      eq_univ_of_forall fun y => ⟨(w y, y), hw y, rfl⟩
    rw [himage] at this
    exact continuousOn_univ.1 this
  let w0 : C(Cube m, Δs n) := ⟨fun x => w (x, 0), hwc.comp (by fun_prop)⟩
  obtain ⟨c, hc⟩ := H.lift (Cube m) g w0 fun x => by
    change q (g x) = H.χ (w (x, 0))
    rw [hw, h0]
  refine ⟨⟨fun p => H.Ψ (c p.1, w p), H.cont (Cube m × I) (c.comp ⟨Prod.fst, continuous_fst⟩)
    ⟨w, hwc⟩⟩, fun x => hc x, ?_⟩
  ext p
  change q (H.Ψ _) = Hm p
  rw [H.hover, hw]

/-- The compact neighbourhood `K` of the barycenter. -/
def K : Set (Δs n) := {z | CellRetract.gauge n z.1 ≤ 1 / 2}

omit H [T2Space B] in
lemma isCompact_K : IsCompact (K (n := n)) :=
  (isClosed_le ((continuous_gauge n).comp continuous_subtype_val) continuous_const).isCompact

/-- Serre away from the image of `K`, by the radial retraction. -/
theorem serreOver_compl_K (hqA : SerreOver q A) : SerreOver q (H.χ '' K)ᶜ := by
  intro m g Hm hH h0
  have hgauge : ∀ s : fibSet H.χ Hm, 1 / 2 < CellRetract.gauge n s.1.1.1 := by
    intro s
    by_contra hle
    push Not at hle
    exact hH ⟨s.1.2, rfl⟩ ⟨s.1.1, hle, s.2⟩
  -- Step 1: retract the initial data
  have : CompactSpace (fibSet H.χ (q.comp g)) := compactSpace_fibSet H.χ (q.comp g)
  obtain ⟨c₀, hc₀⟩ := H.lift (fibSet H.χ (q.comp g))
    (g.comp ⟨fun s => s.1.2, by fun_prop⟩) ⟨fun s => s.1.1, by fun_prop⟩ fun s => s.2.symm
  let G₀ : C(fibSet H.χ (q.comp g), E) :=
    ⟨fun s => H.Ψ (c₀ s, ρ s.1.1), H.cont _ c₀
      ⟨_, continuous_ρ.comp (continuous_fst.comp continuous_subtype_val)⟩⟩
  have hG₀bd : ∀ s : fibSet H.χ (q.comp g), IsBd s.1.1 → G₀ s = g s.1.2 := by
    intro s hb
    change H.Ψ (c₀ s, ρ s.1.1) = g s.1.2
    rw [ρ_of_isBd hb]
    exact hc₀ s
  obtain ⟨g', hg'A, hg'S⟩ := exists_glue_cell H.isClosed H.χ H.cov (q.comp g) g G₀
    (fun s s' hs => by
      rcases H.fib_eq_or_bd s s' hs with rfl | ⟨hb, hb'⟩
      · rfl
      · rw [hG₀bd s hb, hG₀bd s' hb', hs])
    (fun s hs => hG₀bd s (H.isBd_of_mem (s.2 ▸ hs)))
  -- Step 2: retract the homotopy
  let G₁ : C(fibSet H.χ Hm, B) :=
    ⟨fun s => H.χ (ρ s.1.1), H.χ.continuous.comp
      (continuous_ρ.comp (continuous_fst.comp continuous_subtype_val))⟩
  have hG₁bd : ∀ s : fibSet H.χ Hm, IsBd s.1.1 → G₁ s = Hm s.1.2 := by
    intro s hb
    change H.χ (ρ s.1.1) = _
    rw [ρ_of_isBd hb]
    exact s.2
  obtain ⟨H', hH'A, hH'S⟩ := exists_glue_cell H.isClosed H.χ H.cov Hm Hm G₁
    (fun s s' hs => by
      rcases H.fib_eq_or_bd s s' hs with rfl | ⟨hb, hb'⟩
      · rfl
      · rw [hG₁bd s hb, hG₁bd s' hb', hs])
    (fun s hs => hG₁bd s (H.isBd_of_mem (s.2 ▸ hs)))
  have hrange : range H' ⊆ A := by
    rintro _ ⟨y, rfl⟩
    by_cases hy : Hm y ∈ A
    · rw [hH'A y hy]; exact hy
    · obtain ⟨z, hz⟩ := (H.cov (Hm y)).resolve_left hy
      let s : fibSet H.χ Hm := ⟨(z, y), hz⟩
      rw [hH'S s]
      exact H.bd _ (ρ_isBd (hgauge s).le)
  have hinit : ∀ x, H' (x, 0) = q (g' x) := by
    intro x
    by_cases hx : q (g x) ∈ A
    · rw [hH'A _ (by rw [h0]; exact hx), hg'A x hx, h0]
    · obtain ⟨z, hz⟩ := (H.cov (q (g x))).resolve_left hx
      let s₀ : fibSet H.χ (q.comp g) := ⟨(z, x), hz⟩
      let s : fibSet H.χ Hm := ⟨(z, (x, 0)), hz.trans (h0 x).symm⟩
      change H' s.1.2 = q (g' s₀.1.2)
      rw [hH'S s, hg'S s₀]
      exact (H.hover _ _).symm
  -- Step 3: solve over `A`
  obtain ⟨L', hL'0, hL'⟩ := hqA m g' H' hrange hinit
  have hL'q : ∀ y, q (L' y) = H' y := fun y => congrArg (fun F : C(Cube m × I, B) => F y) hL'
  -- Step 4: push the solution back along the trivialization
  have : CompactSpace (fibSet H.χ Hm) := compactSpace_fibSet H.χ Hm
  obtain ⟨c, hc⟩ := H.lift (fibSet H.χ Hm) (L'.comp ⟨fun s => s.1.2, by fun_prop⟩)
    ⟨fun s => ρ s.1.1, continuous_ρ.comp (continuous_fst.comp continuous_subtype_val)⟩
    fun s => by
      change q (L' s.1.2) = H.χ (ρ s.1.1)
      rw [hL'q, hH'S s]
      rfl
  let G : C(fibSet H.χ Hm, E) :=
    ⟨fun s => H.Ψ (c s, s.1.1), H.cont _ c
      ⟨_, continuous_fst.comp continuous_subtype_val⟩⟩
  have hGbd : ∀ s : fibSet H.χ Hm, IsBd s.1.1 → G s = L' s.1.2 := by
    intro s hb
    change H.Ψ (c s, s.1.1) = _
    conv_lhs => rw [← ρ_of_isBd hb]
    exact hc s
  obtain ⟨L, hLA, hLS⟩ := exists_glue_cell H.isClosed H.χ H.cov Hm L' G
    (fun s s' hs => by
      rcases H.fib_eq_or_bd s s' hs with rfl | ⟨hb, hb'⟩
      · rfl
      · rw [hGbd s hb, hGbd s' hb', hs])
    (fun s hs => hGbd s (H.isBd_of_mem (s.2 ▸ hs)))
  refine ⟨L, fun x => ?_, ?_⟩
  · by_cases hx : Hm (x, 0) ∈ A
    · rw [hLA _ hx, hL'0, hg'A x (by change q (g x) ∈ A; rw [← h0]; exact hx)]
    · obtain ⟨z, hz⟩ := (H.cov (Hm (x, 0))).resolve_left hx
      let s : fibSet H.χ Hm := ⟨(z, (x, 0)), hz⟩
      let s₀ : fibSet H.χ (q.comp g) := ⟨(z, x), hz.trans (h0 x)⟩
      have e1 : H.Ψ (c s, ρ z) = H.Ψ (c₀ s₀, ρ z) := by
        have := hc s
        change H.Ψ (c s, ρ z) = L' (x, 0) at this
        rw [this, hL'0]
        exact hg'S s₀
      have e2 := H.Ψinj _ _ _ e1
      change L s.1.2 = g x
      rw [hLS s]
      change H.Ψ (c s, z) = g x
      rw [e2]
      exact hc₀ s₀
  · ext y
    change q (L y) = Hm y
    by_cases hy : Hm y ∈ A
    · rw [hLA y hy, hL'q, hH'A y hy]
    · obtain ⟨z, hz⟩ := (H.cov (Hm y)).resolve_left hy
      let s : fibSet H.χ Hm := ⟨(z, y), hz⟩
      change q (L s.1.2) = Hm y
      rw [hLS s]
      change q (H.Ψ (c s, z)) = Hm y
      rw [H.hover]
      exact hz

/-- **Attaching a trivialized cell preserves the Serre property.** -/
theorem isSerre (hqA : SerreOver q A) : IsSerre q := by
  have hχK : IsClosed (H.χ '' K) := (isCompact_K.image H.χ.continuous).isClosed
  refine isSerre_of_isOpenCover (fun i : Bool => if i then (H.χ '' K)ᶜ else Aᶜ)
    (fun i => by cases i <;> simp [hχK.isOpen_compl, H.isClosed.isOpen_compl])
    (fun b => ?_) (fun i => by cases i <;> simp [H.serreOver_compl, H.serreOver_compl_K hqA])
  by_cases hb : b ∈ A
  · refine ⟨true, ?_⟩
    simp only
    rintro ⟨z, hz, rfl⟩
    exact H.int z (pos_of_gauge_le hz) hb
  · exact ⟨false, by simpa using hb⟩

end CellHyp

end QuillenCell

/-! ### Restriction to a subspace of the base -/

section Restrict

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- The restriction of `q` over a subset `Y` of the base. -/
def restrictBase (q : C(E, B)) (Y : Set B) : C(q ⁻¹' Y, Y) :=
  ⟨fun e => ⟨q e, e.2⟩, by fun_prop⟩

theorem SerreOver.restrictBase {q : C(E, B)} {U : Set B} (hq : SerreOver q U) (Y : Set B) :
    SerreOver (restrictBase q Y) (Subtype.val ⁻¹' U) := by
  intro m g H hH h0
  obtain ⟨L, hL0, hL⟩ := hq m ((⟨Subtype.val, continuous_subtype_val⟩ : C(q ⁻¹' Y, E)).comp g)
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(Y, B)).comp H)
    (by rintro _ ⟨y, rfl⟩; exact hH ⟨y, rfl⟩) fun x => congrArg Subtype.val (h0 x)
  have hLq : ∀ y, q (L y) = (H y : B) := fun y => congrArg (fun F : C(Cube m × I, B) => F y) hL
  refine ⟨⟨fun y => ⟨L y, by rw [mem_preimage, hLq]; exact (H y).2⟩, by fun_prop⟩,
    fun x => Subtype.ext (hL0 x), ?_⟩
  ext y
  exact hLq y

theorem IsSerre.serreOver_of_restrictBase {q : C(E, B)} {Y : Set B}
    (hq : IsSerre (restrictBase q Y)) : SerreOver q Y := by
  intro m g H hH h0
  let g' : C(Cube m, q ⁻¹' Y) := ⟨fun x => ⟨g x, by rw [mem_preimage, ← h0]; exact hH ⟨_, rfl⟩⟩,
    by fun_prop⟩
  let H' : C(Cube m × I, Y) := ⟨fun y => ⟨H y, hH ⟨y, rfl⟩⟩, by fun_prop⟩
  obtain ⟨L, hL0, hL⟩ := hq m g' H' (subset_univ _) fun x => Subtype.ext (h0 x)
  refine ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(q ⁻¹' Y, E)).comp L,
    fun x => congrArg Subtype.val (hL0 x), ?_⟩
  ext y
  exact congrArg (fun F : C(Cube m × I, Y) => (F y : B)) hL

end Restrict

end StableAdams.GammaSpaceHomotopyTheory.Serre
