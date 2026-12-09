module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Mathlib.Topology.MetricSpace.HausdorffDimension
import StableAdams.Topology.CWComplex.HomotopyExtension.RelCWComplex

@[expose] public section

/-!
# Cellular approximation for classical relative CW complexes

Replaces the Tau input `cw-cellular-approximation-input`.

Conventions: Mathlib's classical `RelCWComplex C D` in a Hausdorff ambient space, characteristic
maps on `closedBall (0 : Fin n → ℝ) 1` (sup norm), and relative skeleta `skeletonLT C n`
(the base `D` together with the cells of dimension `< n`, so `skeletonLT C 0 = D`). A map
`g : C → C'` is cellular when `g (skeletonLT C n) ⊆ skeletonLT C' n` for every `n : ℕ∞`.

* `finite_cellsMeeting_of_isCompact`: a compact subset of a Hausdorff relative CW complex meets
  only finitely many open cells; hence it lies in a finite skeleton.
* `exists_homotopy_avoid_center`, `exists_homotopy_radial`, `exists_pushOff`: for `k < N`, a map
  `I^k → Y` is homotopic, relative to the points not sent into an open `N`-cell, to a map missing
  that open cell (smooth approximation plus `dimH` of `C¹` ranges, then radial projection).
* `exists_compress`: every map `I^k → C'` is homotopic, through maps into `C'` and relative to
  the points already in `skeletonLT C' (k + 1)`, to a map into `skeletonLT C' (k + 1)`.
* `exists_cellular_stage`: the skeleton-by-skeleton step, by the homotopy extension property of
  the subcomplex `skeletonLT C (n + 1)`.
* `cellular_approximation`: a map `f : C → C'` with `f(D) ⊆ D'` is homotopic relative to `D` to
  a cellular map; `cellular_approximation_cw`: the empty-base case.

No finiteness of cells or dimension is assumed; the stage homotopies are concatenated on the time
intervals `[1 - 2⁻ⁿ, 1 - 2⁻⁽ⁿ⁺¹⁾]` and assembled by the weak topology of `C × I`.
-/

open Topology Set Metric Filter unitInterval

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.CWHEP

open RelCWComplex

/-! ### Compact sets meet finitely many cells -/

section FiniteCells

variable {X : Type u} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

variable (C) in
/-- The cells (of all dimensions) whose open cell meets the set `K`. -/
def cellsMeeting (K : Set X) : Set (Σ n, cell C n) := {p | (K ∩ openCell p.1 p.2).Nonempty}

theorem eq_of_mem_openCell {n m : ℕ} {j : cell C n} {i : cell C m} {x : X}
    (hj : x ∈ openCell n j) (hi : x ∈ openCell m i) :
    (⟨n, j⟩ : Σ n, cell C n) = ⟨m, i⟩ :=
  eq_of_not_disjoint_openCell (Set.not_disjoint_iff.2 ⟨x, hj, hi⟩)

/-- A closed cell meets only finitely many open cells. -/
theorem finite_cellsMeeting_closedCell (n : ℕ) (j : cell C n) :
    (cellsMeeting C (closedCell n j)).Finite := by
  classical
  obtain ⟨Jf, hI⟩ := cellFrontier_subset_finite_openCell n j
  refine ((Set.finite_singleton (⟨n, j⟩ : Σ n, cell C n)).union
    ((Finset.range n).finite_toSet.biUnion fun m _ =>
      (Jf m).finite_toSet.image (fun i => (⟨m, i⟩ : Σ n, cell C n)))).subset ?_
  rintro ⟨m, i⟩ ⟨x, hx, hxi⟩
  rw [← cellFrontier_union_openCell_eq_closedCell] at hx
  rcases hx with hx | hx
  · rcases hI hx with hD | hx'
    · exact absurd hD ((disjointBase m i).notMem_of_mem_left hxi)
    · simp only [mem_iUnion] at hx'
      obtain ⟨l, hl, i', hi', hxl⟩ := hx'
      refine Or.inr (mem_biUnion (x := l) (Finset.mem_coe.2 (Finset.mem_range.2 hl)) ?_)
      exact ⟨i', hi', (eq_of_mem_openCell hxi hxl).symm⟩
  · exact Or.inl (eq_of_mem_openCell hxi hx)

variable [T2Space X]

/-- **A compact subset of a Hausdorff relative CW complex meets only finitely many open cells.** -/
theorem finite_cellsMeeting_of_isCompact {K : Set X} (hK : IsCompact K) :
    (cellsMeeting C K).Finite := by
  classical
  set S := cellsMeeting C K
  choose x hx using fun p : S => p.2
  have hinj : Function.Injective x := by
    intro p q hpq
    have := eq_of_mem_openCell (hx p).2 (hpq ▸ (hx q).2)
    exact Subtype.ext this
  have hcl : ∀ T ⊆ range x, IsClosed T := by
    intro T hT
    refine (RelCWComplex.closed C T (hT.trans ?_)).2 ⟨fun n j => ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact openCell_subset_complex _ _ (hx p).2
    · refine Set.Finite.isClosed ?_
      have hfin := (finite_cellsMeeting_closedCell (C := C) n j).preimage
        (Subtype.val_injective (p := (· ∈ S))).injOn
      refine (hfin.image x).subset ?_
      rintro y ⟨hyT, hyc⟩
      obtain ⟨p, rfl⟩ := hT hyT
      exact ⟨p, ⟨x p, hyc, (hx p).2⟩, rfl⟩
    · convert isClosed_empty
      refine eq_empty_iff_forall_notMem.2 fun y ⟨hyT, hyD⟩ => ?_
      obtain ⟨p, rfl⟩ := hT hyT
      exact (disjointBase p.1.1 p.1.2).notMem_of_mem_left (hx p).2 hyD
  have hcpt : IsCompact (range x) :=
    hK.of_isClosed_subset (hcl _ subset_rfl) (range_subset_iff.2 fun p => (hx p).1)
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover (fun p : S => (range x \ {x p})ᶜ)
    (fun p => (hcl _ sdiff_subset).isOpen_compl)
    (fun y hy => mem_iUnion.2 (by
      obtain ⟨p, rfl⟩ := hy
      exact ⟨p, fun h => h.2 rfl⟩))
  refine (t.finite_toSet.image Subtype.val).subset fun p hp => ?_
  obtain ⟨q, hq, hqp⟩ := mem_iUnion₂.1 (ht ⟨⟨p, hp⟩, rfl⟩)
  have hxq : x ⟨p, hp⟩ = x q := by
    by_contra hne
    exact hqp ⟨⟨_, rfl⟩, hne⟩
  exact ⟨q, hq, by rw [← hinj hxq]⟩

/-- A compact subset of a Hausdorff relative CW complex lies in a finite skeleton. -/
theorem exists_subset_skeletonLT_of_isCompact {K : Set X} (hK : IsCompact K) (hKC : K ⊆ C) :
    ∃ N : ℕ, K ⊆ (skeletonLT C N : Set X) := by
  classical
  obtain ⟨t, ht⟩ := (finite_cellsMeeting_of_isCompact (C := C) hK).exists_finset_coe
  refine ⟨t.sup fun p => p.1 + 1, fun y hy => ?_⟩
  have hyC := hKC hy
  rw [← union_iUnion_openCell_eq_complex (C := C)] at hyC
  simp only [mem_union, mem_iUnion] at hyC
  rcases hyC with hD | ⟨m, i, hyi⟩
  · exact (skeletonLT C _).base_subset hD
  · have hmem : (⟨m, i⟩ : Σ n, cell C n) ∈ t := by
      rw [← Finset.mem_coe, ht]; exact ⟨y, hy, hyi⟩
    have hle : m + 1 ≤ t.sup fun p => p.1 + 1 := Finset.le_sup (f := fun p => p.1 + 1) hmem
    exact skeletonLT_mono (C := C) (by exact_mod_cast hle) (openCell_subset_skeletonLT m i hyi)

/-- A compact subset of `skeletonLT C (M + 1)` lies in `skeletonLT C M` together with finitely
many open `M`-cells. -/
theorem exists_finset_of_subset_skeletonLT_succ {K : Set X} (hK : IsCompact K) (M : ℕ)
    (hKM : K ⊆ (skeletonLT C ((M + 1 : ℕ) : ℕ∞) : Set X)) :
    ∃ J : Finset (cell C M),
      K ⊆ (skeletonLT C (M : ℕ∞) : Set X) ∪ ⋃ e ∈ J, openCell M e := by
  classical
  have hfin := (finite_cellsMeeting_of_isCompact (C := C) hK).preimage
    (f := fun e : cell C M => (⟨M, e⟩ : Σ n, cell C n)) (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2)
  refine ⟨hfin.toFinset, fun y hy => ?_⟩
  rcases mem_skeletonLT_iff.1 (hKM hy) with hD | ⟨m, hm, i, hyi⟩
  · exact Or.inl ((skeletonLT C _).base_subset hD)
  · have hm' : m < M + 1 := by exact_mod_cast hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm' with hlt | rfl
    · exact Or.inl (skeletonLT_mono (C := C) (by exact_mod_cast hlt)
        (openCell_subset_skeletonLT m i hyi))
    · exact Or.inr (mem_biUnion (x := i) (by simpa using ⟨y, hy, hyi⟩) hyi)

end FiniteCells


/-! ### Generic homotopy helpers -/

section Helpers

variable {P W : Type*} [TopologicalSpace P] [TopologicalSpace W]

/-- A function continuous on an open set `O` and agreeing with a continuous function off a closed
set `A ⊆ O` is continuous. -/
theorem continuous_of_continuousOn_of_eq_off {F g : P → W} {O A : Set P} (hO : IsOpen O)
    (hA : IsClosed A) (hAO : A ⊆ O) (hF : ContinuousOn F O) (hg : Continuous g)
    (hFg : ∀ x, x ∉ A → F x = g x) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ O
  · exact hF.continuousAt (hO.mem_nhds hx)
  · have hxA : x ∉ A := fun h => hx (hAO h)
    have : g =ᶠ[𝓝 x] F :=
      Filter.eventually_of_mem (hA.isOpen_compl.mem_nhds hxA) fun y hy => (hFg y hy).symm
    exact hg.continuousAt.congr this

variable {f g h : C(P, W)} {S : Set P}

theorem homotopyRel_trans_mem {Pr : W → Prop} (H₁ : f.HomotopyRel g S) (H₂ : g.HomotopyRel h S)
    (h₁ : ∀ p, Pr (H₁ p)) (h₂ : ∀ p, Pr (H₂ p)) (p : I × P) : Pr ((H₁.trans H₂) p) := by
  change Pr ((H₁.toHomotopy.trans H₂.toHomotopy) p)
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact h₁ _
  · exact h₂ _

/-- A homotopy relative to `S` is relative to every subset of `S`. -/
def homotopyRelMono (H : f.HomotopyRel g S) {T : Set P} (hT : T ⊆ S) : f.HomotopyRel g T :=
  { toHomotopy := H.toHomotopy, prop' := fun t _ hx => H.eq_fst t (hT hx) }

theorem homotopyRelMono_apply (H : f.HomotopyRel g S) {T : Set P} (hT : T ⊆ S) (p : I × P) :
    homotopyRelMono H hT p = H p := rfl

/-- Transport of a relative homotopy along an equality of the relative sets. -/
def homotopyRelCongr (H : f.HomotopyRel g S) {T : Set P} (hT : T = S) : f.HomotopyRel g T :=
  homotopyRelMono H hT.le

theorem homotopyRelCongr_apply (H : f.HomotopyRel g S) {T : Set P} (hT : T = S) (p : I × P) :
    homotopyRelCongr H hT p = H p := rfl

end Helpers

/-! ### Cell coordinates -/

section CellCoord

variable {Y : Type v} [TopologicalSpace Y] {C' D' : Set Y} [RelCWComplex C' D']

theorem openCell_eq_target' (N : ℕ) (e : cell C' N) : openCell N e = (map N e).target := by
  rw [openCell, ← source_eq N e, PartialEquiv.image_source_eq_target]

theorem cell_symm_mem_ball {N : ℕ} {e : cell C' N} {y : Y} (hy : y ∈ openCell N e) :
    (map N e).symm y ∈ ball (0 : Fin N → ℝ) 1 := by
  rw [← source_eq N e]
  rw [openCell_eq_target'] at hy
  exact (map N e).map_target hy

theorem map_symm_eq {N : ℕ} {e : cell C' N} {y : Y} (hy : y ∈ openCell N e) :
    map N e ((map N e).symm y) = y := by
  rw [openCell_eq_target'] at hy
  exact (map N e).right_inv hy

theorem symm_map_eq {N : ℕ} {e : cell C' N} {v : Fin N → ℝ} (hv : v ∈ ball (0 : Fin N → ℝ) 1) :
    (map N e).symm (map N e v) = v := by
  rw [← source_eq N e] at hv
  exact (map N e).left_inv hv

theorem map_mem_openCell {N : ℕ} {e : cell C' N} {v : Fin N → ℝ}
    (hv : v ∈ ball (0 : Fin N → ℝ) 1) : map N e v ∈ openCell N e :=
  mem_image_of_mem _ hv

theorem map_mem_closedCell {N : ℕ} {e : cell C' N} {v : Fin N → ℝ}
    (hv : v ∈ closedBall (0 : Fin N → ℝ) 1) : map N e v ∈ closedCell N e :=
  mem_image_of_mem _ hv

theorem continuousOn_symm_comp {Q : Type*} [TopologicalSpace Q] (b : C(Q, Y)) (N : ℕ)
    (e : cell C' N) :
    ContinuousOn (fun x => (map N e).symm (b x)) (b ⁻¹' openCell N e) :=
  (continuousOn_symm N e).comp b.continuous.continuousOn fun x hx => by
    rw [mem_preimage, openCell_eq_target'] at hx
    exact hx

variable [T2Space Y]

theorem isClosed_image_closedBall (N : ℕ) (e : cell C' N) {r : ℝ} (hr : r ≤ 1) :
    IsClosed (map N e '' closedBall (0 : Fin N → ℝ) r) :=
  ((isCompact_closedBall 0 r).image_of_continuousOn
    ((continuousOn N e).mono (closedBall_subset_closedBall hr))).isClosed

omit [T2Space Y] in
theorem mem_image_closedBall_iff {N : ℕ} {e : cell C' N} {r : ℝ} (hr : r < 1) {y : Y} :
    y ∈ map N e '' closedBall (0 : Fin N → ℝ) r ↔
      y ∈ openCell N e ∧ ‖(map N e).symm y‖ ≤ r := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hvb : v ∈ ball (0 : Fin N → ℝ) 1 :=
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hv).trans_lt hr)
    exact ⟨map_mem_openCell hvb, by rw [symm_map_eq hvb]; exact mem_closedBall_zero_iff.1 hv⟩
  · rintro ⟨hy, hr'⟩
    exact ⟨_, mem_closedBall_zero_iff.2 hr', map_symm_eq hy⟩

open scoped Classical in
/-- **Radial modification inside a cell.** Modifying a map `b` only at the points sent into the
open cell `e`, through a deformation `ψ` of the punctured closed ball fixing the sphere, gives a
continuous homotopy. -/
theorem continuous_radialModify {Q : Type*} [TopologicalSpace Q] (b : C(Q, Y)) {N : ℕ}
    (e : cell C' N) (hO : IsOpen (b ⁻¹' openCell N e)) (ψ : I × (Fin N → ℝ) → (Fin N → ℝ))
    (hψ : ContinuousOn ψ (univ ×ˢ (closedBall 0 1 \ {0})))
    (hψmem : ∀ t y, y ∈ closedBall (0 : Fin N → ℝ) 1 \ {0} → ψ (t, y) ∈ closedBall 0 1)
    (hψfix : ∀ t (y : Fin N → ℝ), ‖y‖ = 1 → ψ (t, y) = y)
    (hne : ∀ x, b x ∈ openCell N e → (map N e).symm (b x) ≠ 0) :
    Continuous fun p : I × Q =>
      if b p.2 ∈ openCell N e then map N e (ψ (p.1, (map N e).symm (b p.2))) else b p.2 := by
  classical
  set v : I × Q → (Fin N → ℝ) := fun p => (map N e).symm (b p.2) with hv_def
  have hvmem : ∀ p : I × Q, b p.2 ∈ openCell N e →
      v p ∈ closedBall (0 : Fin N → ℝ) 1 \ {0} :=
    fun p hp => ⟨ball_subset_closedBall (cell_symm_mem_ball hp), hne _ hp⟩
  have hinner : ContinuousOn (fun p : I × Q => map N e (ψ (p.1, v p)))
      (univ ×ˢ (b ⁻¹' openCell N e)) := by
    have h1 : ContinuousOn (fun p : I × Q => (p.1, v p)) (univ ×ˢ (b ⁻¹' openCell N e)) :=
      continuous_fst.continuousOn.prodMk
        ((continuousOn_symm_comp b N e).comp continuous_snd.continuousOn fun p hp => hp.2)
    exact (continuousOn N e).comp (hψ.comp h1 fun p hp => ⟨trivial, hvmem p hp.2⟩)
      fun p hp => hψmem _ _ (hvmem p hp.2)
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  by_cases h₀ : b p₀.2 ∈ openCell N e
  · have hnhds : univ ×ˢ (b ⁻¹' openCell N e) ∈ 𝓝 p₀ :=
      (isOpen_univ.prod hO).mem_nhds ⟨trivial, h₀⟩
    refine (hinner.continuousAt hnhds).congr ?_
    filter_upwards [hnhds] with p hp
    simp only [hv_def, show b p.2 ∈ openCell N e from hp.2, ite_true]
  · rw [continuousAt_iff_ultrafilter]
    intro 𝒰 h𝒰
    have hb : Tendsto (fun p : I × Q => b p.2) 𝒰 (𝓝 (b p₀.2)) :=
      ((b.continuous.comp continuous_snd).tendsto p₀).mono_left h𝒰
    simp only [h₀, ite_false]
    rcases 𝒰.mem_or_compl_mem {p : I × Q | b p.2 ∈ openCell N e} with hA | hA
    · have hA' : {p : I × Q | b p.2 ∈ openCell N e} ∈ (𝒰 : Filter (I × Q)) := hA
      have hvc : ↑(𝒰.map v) ≤ 𝓟 (closedBall (0 : Fin N → ℝ) 1) := by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        exact mem_of_superset hA' fun p hp => (hvmem p hp).1
      obtain ⟨y, hy, hyl⟩ := (isCompact_closedBall (0 : Fin N → ℝ) 1).ultrafilter_le_nhds _ hvc
      rw [Ultrafilter.coe_map] at hyl
      have hvy : Tendsto v 𝒰 (𝓝[closedBall 0 1] y) :=
        tendsto_nhdsWithin_iff.2 ⟨hyl, Filter.eventually_of_mem hA' fun p hp => (hvmem p hp).1⟩
      have hΦv : Tendsto (fun p => map N e (v p)) 𝒰 (𝓝 (map N e y)) :=
        ((continuousOn N e) y hy).tendsto.comp hvy
      have hΦv' : Tendsto (fun p => map N e (v p)) 𝒰 (𝓝 (b p₀.2)) :=
        hb.congr' (Filter.eventually_of_mem hA' fun p hp => (map_symm_eq hp).symm)
      have hyeq : map N e y = b p₀.2 := tendsto_nhds_unique hΦv hΦv'
      have hy1 : ‖y‖ = 1 := by
        refine le_antisymm (mem_closedBall_zero_iff.1 hy) (not_lt.1 fun hlt => h₀ ?_)
        rw [← hyeq]
        exact map_mem_openCell (mem_ball_zero_iff.2 hlt)
      have hy0 : y ∈ closedBall (0 : Fin N → ℝ) 1 \ {0} := by
        refine ⟨hy, fun h => ?_⟩
        rw [mem_singleton_iff] at h
        rw [h, norm_zero] at hy1
        exact zero_ne_one hy1
      have hpair : Tendsto (fun p : I × Q => (p.1, v p)) 𝒰
          (𝓝[univ ×ˢ (closedBall 0 1 \ {0})] (p₀.1, y)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.eventually_of_mem hA' fun p hp =>
          ⟨trivial, hvmem p hp⟩⟩
        exact ((continuous_fst.tendsto p₀).mono_left h𝒰).prodMk_nhds hyl
      have hψt : Tendsto (fun p : I × Q => ψ (p.1, v p)) 𝒰 (𝓝[closedBall 0 1] y) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.eventually_of_mem hA' fun p hp =>
          hψmem _ _ (hvmem p hp)⟩
        have := (hψ (p₀.1, y) ⟨trivial, hy0⟩).tendsto.comp hpair
        rwa [hψfix _ _ hy1] at this
      have := ((continuousOn N e) y hy).tendsto.comp hψt
      rw [hyeq] at this
      refine this.congr' (Filter.eventually_of_mem hA' fun p hp => ?_)
      simp only [Function.comp_apply, hv_def, show b p.2 ∈ openCell N e from hp, ite_true]
    · refine hb.congr' (Filter.eventually_of_mem hA fun p hp => ?_)
      simp only [show b p.2 ∉ openCell N e from hp, ite_false]

end CellCoord


/-! ### Pushing a map off a cell of higher dimension -/

section PushOff

variable {Y : Type v} [TopologicalSpace Y] [T2Space Y] {C' D' : Set Y} [RelCWComplex C' D']

open scoped Classical in
/-- **Missing a point.** If `k < N`, a map `b : I^k → Y` is homotopic, relative to the points not
sent into the open `N`-cell `e`, to a map whose cell coordinates never vanish: the composite of
the cell coordinates with a smooth approximation misses a point (`dimH` of the range of a `C¹`
map out of `ℝ^k` is at most `k`), and a cut-off linear homotopy moves the map onto the
approximation near the centre of the cell. -/
theorem exists_homotopy_avoid_center {k N : ℕ} (hkN : k < N) (e : cell C' N)
    (b : C(Fin k → I, Y)) (hO : IsOpen (b ⁻¹' openCell N e)) :
    ∃ b₁ : C(Fin k → I, Y), ∃ H : b.HomotopyRel b₁ {x | b x ∉ openCell N e},
      (∀ p, H p ∈ range b ∪ openCell N e) ∧ (∀ x, b₁ x ∈ openCell N e ↔ b x ∈ openCell N e) ∧
      ∀ x, b₁ x ∈ openCell N e → (map N e).symm (b₁ x) ≠ 0 := by
  set O := b ⁻¹' openCell N e with hO_def
  let u : (Fin k → I) → (Fin N → ℝ) := fun x => (map N e).symm (b x)
  have hu : ContinuousOn u O := continuousOn_symm_comp b N e
  have humem : ∀ x ∈ O, ‖u x‖ < 1 := fun x hx => mem_ball_zero_iff.1 (cell_symm_mem_ball hx)
  -- the cut-off coordinates, extended by zero
  let τ : ℝ → ℝ := fun r => max 0 (min 1 (15 - 16 * r))
  have hτc : Continuous τ := by fun_prop
  let W : (Fin k → I) → (Fin N → ℝ) := fun x => if b x ∈ openCell N e then τ ‖u x‖ • u x else 0
  have hW : Continuous W := by
    refine continuous_of_continuousOn_of_eq_off hO
      ((isClosed_image_closedBall N e (r := 15 / 16) (by norm_num)).preimage b.continuous)
      (fun x hx => ((mem_image_closedBall_iff (by norm_num)).1 hx).1)
      (ContinuousOn.congr (f := fun x => τ ‖u x‖ • u x)
        ((hτc.comp_continuousOn hu.norm).smul hu) fun x hx => by
          simp only [W, show b x ∈ openCell N e from hx, ite_true])
      (continuous_const (y := (0 : Fin N → ℝ))) fun x hx => ?_
    by_cases hxO : b x ∈ openCell N e
    · have h1 : 15 / 16 < ‖u x‖ := by
        by_contra h
        exact hx ((mem_image_closedBall_iff (by norm_num)).2 ⟨hxO, not_lt.1 h⟩)
      have hτ : τ ‖u x‖ = 0 := max_eq_left (min_le_of_right_le (by linarith))
      simp only [W, hxO, ite_true, hτ, zero_smul]
    · simp only [W, hxO, ite_false]
  -- smooth approximation of `W` in cube coordinates
  let cl : (Fin k → ℝ) → (Fin k → I) := fun w i => StableAdams.ArithmeticFractureSquare.PathModels.projI (w i)
  have hcl : Continuous cl := continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)
  let co : (Fin k → I) → (Fin k → ℝ) := fun x i => (x i : ℝ)
  have hco : Continuous co := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hclco : ∀ x, cl (co x) = x := fun x => funext fun i => NDR.projI_coe (x i)
  obtain ⟨V, hVs, hVc, -⟩ := (hW.comp hcl).exists_contDiff_approx (ε := fun _ => (1 / 16 : ℝ)) 1
    continuous_const fun _ => by norm_num
  have hVd : Differentiable ℝ V := hVs.differentiable (by simp)
  have hdense := hVd.dense_compl_range_of_finrank_lt_finrank
    (by simpa only [Module.finrank_fin_fun] using hkN)
  obtain ⟨y₀, hy₀b, hy₀V⟩ := hdense.inter_open_nonempty (ball (0 : Fin N → ℝ) (1 / 16)) isOpen_ball
    ⟨0, mem_ball_self (by norm_num)⟩
  have hy₀ : ‖y₀‖ < 1 / 16 := mem_ball_zero_iff.1 hy₀b
  have hVW : ∀ x, ‖V (co x) - W x‖ < 1 / 16 := fun x => by
    have := hVc (co x)
    rwa [dist_eq_norm, Function.comp_apply, hclco] at this
  -- the cut-off linear homotopy to the approximation
  let sg : ℝ → ℝ := fun r => max 0 (min 1 (7 - 8 * r))
  have hsgc : Continuous sg := by fun_prop
  have hsg0 : ∀ r, 0 ≤ sg r := fun r => le_max_left _ _
  have hsg1 : ∀ r, sg r ≤ 1 := fun r => max_le zero_le_one (min_le_left _ _)
  let w : (Fin k → I) → (Fin N → ℝ) := fun x => V (co x) - y₀ - u x
  let G : I × (Fin k → I) → (Fin N → ℝ) := fun p => u p.2 + ((p.1 : ℝ) * sg ‖u p.2‖) • w p.2
  have hGsmall : ∀ p : I × (Fin k → I), p.2 ∈ O → sg ‖u p.2‖ ≠ 0 →
      ‖u p.2‖ < 7 / 8 ∧ ‖G p - u p.2‖ < 1 / 8 := by
    intro p hp hsg
    have hlt : ‖u p.2‖ < 7 / 8 := by
      by_contra h
      exact hsg (max_eq_left (min_le_of_right_le (by linarith)))
    have hWu : W p.2 = u p.2 := by
      have hτ : τ ‖u p.2‖ = 1 := by
        simp only [τ]
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      simp only [W, show b p.2 ∈ openCell N e from hp, ite_true, hτ, one_smul]
    have hw : ‖w p.2‖ < 1 / 8 := by
      have : w p.2 = (V (co p.2) - W p.2) - y₀ := by simp only [w, hWu]; abel
      rw [this]
      calc ‖(V (co p.2) - W p.2) - y₀‖ ≤ ‖V (co p.2) - W p.2‖ + ‖y₀‖ := norm_sub_le _ _
        _ < 1 / 16 + 1 / 16 := add_lt_add (hVW _) hy₀
        _ = 1 / 8 := by norm_num
    refine ⟨hlt, ?_⟩
    have hc0 : 0 ≤ (p.1 : ℝ) * sg ‖u p.2‖ := mul_nonneg p.1.2.1 (hsg0 _)
    have hc1 : (p.1 : ℝ) * sg ‖u p.2‖ ≤ 1 := by
      nlinarith [p.1.2.1, p.1.2.2, hsg0 ‖u p.2‖, hsg1 ‖u p.2‖]
    simp only [G, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    calc (p.1 : ℝ) * sg ‖u p.2‖ * ‖w p.2‖ ≤ 1 * ‖w p.2‖ :=
          mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
      _ < 1 / 8 := by rw [one_mul]; exact hw
  have hGfix : ∀ p : I × (Fin k → I), sg ‖u p.2‖ = 0 → G p = u p.2 := fun p h => by
    simp only [G, h, mul_zero, zero_smul, add_zero]
  have hGball : ∀ p : I × (Fin k → I), p.2 ∈ O → G p ∈ ball (0 : Fin N → ℝ) 1 := by
    intro p hp
    rw [mem_ball_zero_iff]
    by_cases hsg : sg ‖u p.2‖ = 0
    · rw [hGfix p hsg]; exact humem _ hp
    · obtain ⟨h1, h2⟩ := hGsmall p hp hsg
      calc ‖G p‖ = ‖u p.2 + (G p - u p.2)‖ := by rw [add_sub_cancel]
        _ ≤ ‖u p.2‖ + ‖G p - u p.2‖ := norm_add_le _ _
        _ < 7 / 8 + 1 / 8 := add_lt_add h1 h2
        _ = 1 := by norm_num
  have hGne : ∀ x ∈ O, G (1, x) ≠ 0 := by
    intro x hx h0
    by_cases hx34 : ‖u x‖ ≤ 3 / 4
    · have hsg : sg ‖u x‖ = 1 := by
        simp only [sg]
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      have : G (1, x) = V (co x) - y₀ := by
        simp only [G, w, hsg, Set.Icc.coe_one, one_mul, one_smul]; abel
      rw [this, sub_eq_zero] at h0
      exact hy₀V ⟨co x, h0⟩
    · have hgt : 3 / 4 < ‖u x‖ := lt_of_not_ge hx34
      have hsmall : ‖G (1, x) - u x‖ < 1 / 8 := by
        by_cases hsg : sg ‖u x‖ = 0
        · rw [hGfix (1, x) hsg, sub_self, norm_zero]; norm_num
        · exact (hGsmall (1, x) hx hsg).2
      rw [h0, zero_sub, norm_neg] at hsmall
      linarith
  -- the homotopy
  let F : I × (Fin k → I) → Y := fun p =>
    if b p.2 ∈ openCell N e then map N e (G p) else b p.2
  have hGc : ContinuousOn G (univ ×ˢ O) := by
    have hu' : ContinuousOn (fun p : I × (Fin k → I) => u p.2) (univ ×ˢ O) :=
      hu.comp continuous_snd.continuousOn fun p hp => hp.2
    have hc : ContinuousOn (fun p : I × (Fin k → I) => (p.1 : ℝ) * sg ‖u p.2‖) (univ ×ˢ O) :=
      (continuous_subtype_val.comp continuous_fst).continuousOn.mul
        (hsgc.comp_continuousOn hu'.norm)
    have hw' : ContinuousOn (fun p : I × (Fin k → I) => w p.2) (univ ×ˢ O) :=
      (((hVd.continuous.comp hco).comp continuous_snd).continuousOn.sub continuousOn_const).sub hu'
    exact hu'.add (hc.smul hw')
  have hF : Continuous F := by
    refine continuous_of_continuousOn_of_eq_off (isOpen_univ.prod hO)
      (isClosed_univ.prod ((isClosed_image_closedBall N e (r := 7 / 8) (by norm_num)).preimage
        b.continuous))
      (fun p hp => ⟨trivial, ((mem_image_closedBall_iff (by norm_num)).1 hp.2).1⟩)
      (ContinuousOn.congr (f := fun p => map N e (G p))
        ((continuousOn N e).comp hGc fun p hp => ball_subset_closedBall (hGball p hp.2))
        fun p hp => by simp only [F, show b p.2 ∈ openCell N e from hp.2, ite_true])
      (b.continuous.comp continuous_snd) fun p hp => ?_
    by_cases hpO : b p.2 ∈ openCell N e
    · have h1 : 7 / 8 < ‖u p.2‖ := by
        by_contra h
        exact hp ⟨trivial, (mem_image_closedBall_iff (by norm_num)).2 ⟨hpO, not_lt.1 h⟩⟩
      have hsg : sg ‖u p.2‖ = 0 := max_eq_left (min_le_of_right_le (by linarith))
      simp only [F, hpO, ite_true, hGfix p hsg, Function.comp_apply]
      exact map_symm_eq hpO
    · simp only [F, hpO, ite_false, Function.comp_apply]
  let b₁ : C(Fin k → I, Y) := ⟨fun x => F (1, x), hF.comp (Continuous.prodMk_right 1)⟩
  have hFin : ∀ p : I × (Fin k → I), b p.2 ∈ openCell N e → F p = map N e (G p) := fun p hp => by
    simp only [F, hp, ite_true]
  have hFout : ∀ p : I × (Fin k → I), b p.2 ∉ openCell N e → F p = b p.2 := fun p hp => by
    simp only [F, hp, ite_false]
  have hb₁iff : ∀ x, b₁ x ∈ openCell N e ↔ b x ∈ openCell N e := by
    intro x
    by_cases hx : b x ∈ openCell N e
    · exact ⟨fun _ => hx, fun _ => by
        show F (1, x) ∈ _
        rw [hFin (1, x) hx]
        exact map_mem_openCell (hGball (1, x) hx)⟩
    · show F (1, x) ∈ _ ↔ _
      rw [hFout (1, x) hx]
  refine ⟨b₁,
    { toFun := F
      continuous_toFun := hF
      map_zero_left := fun x => by
        by_cases hx : b x ∈ openCell N e
        · show F (0, x) = b x
          rw [hFin (0, x) hx]
          have : G (0, x) = u x := by simp only [G, Set.Icc.coe_zero, zero_mul, zero_smul, add_zero]
          rw [this]
          exact map_symm_eq hx
        · exact hFout (0, x) hx
      map_one_left := fun _ => rfl
      prop' := fun t x hx => hFout (t, x) hx }, fun p => ?_, hb₁iff, fun x hx => ?_⟩
  · show F p ∈ _
    by_cases hp : b p.2 ∈ openCell N e
    · rw [hFin p hp]; exact Or.inr (map_mem_openCell (hGball p hp))
    · rw [hFout p hp]; exact Or.inl ⟨p.2, rfl⟩
  · have hx' : b x ∈ openCell N e := (hb₁iff x).1 hx
    show (map N e).symm (F (1, x)) ≠ 0
    rw [hFin (1, x) hx', symm_map_eq (hGball (1, x) hx')]
    exact hGne x hx'

open scoped Classical in
/-- **Radial projection off the centre of a cell.** A map whose cell coordinates never vanish is
homotopic, relative to the points not sent into the open cell, to a map sending those points
onto the cell frontier. -/
theorem exists_homotopy_radial {Q : Type*} [TopologicalSpace Q] {N : ℕ} (e : cell C' N)
    (b : C(Q, Y)) (hO : IsOpen (b ⁻¹' openCell N e))
    (hne : ∀ x, b x ∈ openCell N e → (map N e).symm (b x) ≠ 0) :
    ∃ b₂ : C(Q, Y), ∃ H : b.HomotopyRel b₂ {x | b x ∉ openCell N e},
      (∀ p, H p ∈ range b ∪ closedCell N e) ∧
        ∀ x, b x ∈ openCell N e → b₂ x ∈ cellFrontier N e := by
  let ψ : I × (Fin N → ℝ) → (Fin N → ℝ) := fun p =>
    ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2‖⁻¹) • p.2
  have hψc : ContinuousOn ψ (univ ×ˢ (closedBall 0 1 \ {0})) := by
    have ht : Continuous fun p : I × (Fin N → ℝ) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    refine ContinuousOn.smul (((continuous_const.sub ht).continuousOn).add
      (ht.continuousOn.mul ((continuous_norm.comp continuous_snd).continuousOn.inv₀ ?_)))
      continuous_snd.continuousOn
    intro p hp
    exact norm_ne_zero_iff.2 hp.2.2
  have hψnorm : ∀ (t : I) (y : Fin N → ℝ), y ≠ 0 → ‖ψ (t, y)‖ = (1 - t) * ‖y‖ + t := by
    intro t y hy
    have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    have hc : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * ‖y‖⁻¹ :=
      add_nonneg (sub_nonneg.2 t.2.2) (mul_nonneg t.2.1 (inv_nonneg.2 (norm_nonneg _)))
    simp only [ψ, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    field_simp
  have hψmem : ∀ t y, y ∈ closedBall (0 : Fin N → ℝ) 1 \ {0} → ψ (t, y) ∈ closedBall 0 1 := by
    intro t y hy
    rw [mem_closedBall_zero_iff, hψnorm t y hy.2]
    have := mem_closedBall_zero_iff.1 hy.1
    nlinarith [t.2.1, t.2.2]
  have hψfix : ∀ t (y : Fin N → ℝ), ‖y‖ = 1 → ψ (t, y) = y := by
    intro t y hy
    simp only [ψ, hy, inv_one, mul_one, sub_add_cancel, one_smul]
  have hF := continuous_radialModify b e hO ψ hψc hψmem hψfix hne
  set F : I × Q → Y := fun p : I × Q =>
    if b p.2 ∈ openCell N e then map N e (ψ (p.1, (map N e).symm (b p.2))) else b p.2 with hF_def
  have hFin : ∀ p : I × Q, b p.2 ∈ openCell N e →
      F p = map N e (ψ (p.1, (map N e).symm (b p.2))) := fun p hp => by
    simp only [hF_def, hp, ite_true]
  have hFout : ∀ p : I × Q, b p.2 ∉ openCell N e → F p = b p.2 := fun p hp => by
    simp only [hF_def, hp, ite_false]
  have hvmem : ∀ x, b x ∈ openCell N e →
      (map N e).symm (b x) ∈ closedBall (0 : Fin N → ℝ) 1 \ {0} :=
    fun x hx => ⟨ball_subset_closedBall (cell_symm_mem_ball hx), hne x hx⟩
  refine ⟨⟨fun x => F (1, x), hF.comp (Continuous.prodMk_right 1)⟩,
    { toFun := F
      continuous_toFun := hF
      map_zero_left := fun x => by
        by_cases hx : b x ∈ openCell N e
        · show F (0, x) = b x
          rw [hFin (0, x) hx]
          have : ψ ((0 : I), (map N e).symm (b x)) = (map N e).symm (b x) := by
            simp only [ψ, Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_smul]
          rw [this]
          exact map_symm_eq hx
        · exact hFout (0, x) hx
      map_one_left := fun _ => rfl
      prop' := fun t x hx => hFout (t, x) hx }, fun p => ?_, fun x hx => ?_⟩
  · show F p ∈ _
    by_cases hp : b p.2 ∈ openCell N e
    · rw [hFin p hp]; exact Or.inr (map_mem_closedCell (hψmem _ _ (hvmem _ hp)))
    · rw [hFout p hp]; exact Or.inl ⟨p.2, rfl⟩
  · show F (1, x) ∈ _
    rw [hFin (1, x) hx]
    refine mem_image_of_mem _ ?_
    rw [mem_sphere_zero_iff_norm, hψnorm 1 _ (hne x hx)]
    simp

/-- **Pushing off a cell.** Let `e` be an open `N`-cell with `k < N` and `R` a closed set disjoint
from it, and let `b : I^k → Y` take values in `R ∪ e`. Then `b` is homotopic, relative to the
points not sent into `e`, to a map with values in `R` together with the frontier of `e`, through
maps with values in `R ∪ ē`. -/
theorem exists_pushOff {k N : ℕ} (hkN : k < N) (e : cell C' N) {R : Set Y} (hR : IsClosed R)
    (hRe : Disjoint R (openCell N e)) (b : C(Fin k → I, Y)) (hb : ∀ x, b x ∈ R ∪ openCell N e) :
    ∃ b' : C(Fin k → I, Y), ∃ H : b.HomotopyRel b' {x | b x ∉ openCell N e},
      (∀ p, H p ∈ R ∪ closedCell N e) ∧ ∀ x, b' x ∈ R ∪ cellFrontier N e := by
  have hO : IsOpen (b ⁻¹' openCell N e) := by
    have : b ⁻¹' openCell N e = (b ⁻¹' R)ᶜ := by
      ext x
      constructor
      · exact fun hx hxR => hRe.notMem_of_mem_left hxR hx
      · exact fun hx => (hb x).resolve_left hx
    rw [this]
    exact (hR.preimage b.continuous).isOpen_compl
  obtain ⟨b₁, H₁, hH₁, hiff, hne⟩ := exists_homotopy_avoid_center hkN e b hO
  have hO₁ : IsOpen (b₁ ⁻¹' openCell N e) := by
    have : b₁ ⁻¹' openCell N e = b ⁻¹' openCell N e := by ext x; exact hiff x
    rw [this]; exact hO
  obtain ⟨b₂, H₂, hH₂, hfr⟩ := exists_homotopy_radial e b₁ hO₁ hne
  have hset : {x | b x ∉ openCell N e} = {x | b₁ x ∉ openCell N e} := by
    ext x; simp only [mem_ofPred_eq, hiff]
  have hb₁ : ∀ x, b₁ x ∈ R ∪ openCell N e := by
    intro x
    by_cases hx : b x ∈ openCell N e
    · exact Or.inr ((hiff x).2 hx)
    · have h1 : H₁ (1, x) = b₁ x := H₁.apply_one x
      rw [← h1, H₁.eq_fst 1 hx]
      exact hb x
  refine ⟨b₂, H₁.trans (homotopyRelCongr H₂ hset), homotopyRel_trans_mem H₁ _ ?_ ?_, fun x => ?_⟩
  · intro p
    rcases hH₁ p with ⟨x, hx⟩ | hp
    · rw [← hx]
      rcases hb x with h | h
      · exact Or.inl h
      · exact Or.inr (openCell_subset_closedCell _ _ h)
    · exact Or.inr (openCell_subset_closedCell _ _ hp)
  · intro p
    rw [homotopyRelCongr_apply]
    rcases hH₂ p with ⟨x, hx⟩ | hp
    · rw [← hx]
      rcases hb₁ x with h | h
      · exact Or.inl h
      · exact Or.inr (openCell_subset_closedCell _ _ h)
    · exact Or.inr hp
  · by_cases hx : b₁ x ∈ openCell N e
    · exact Or.inr (hfr x hx)
    · have h2 : H₂ (1, x) = b₂ x := H₂.apply_one x
      rw [← h2, H₂.eq_fst 1 hx]
      exact (hb₁ x).resolve_right hx |> Or.inl

end PushOff


/-! ### Compression into a skeleton -/

section Compress

variable {Y : Type v} [TopologicalSpace Y] [T2Space Y] {C' D' : Set Y} [RelCWComplex C' D']

/-- **Compression into the skeleton** (the pair `(C', skeletonLT C' (k + 1))` is `k`-connected).
Every map `b : I^k → C'` is homotopic, through maps into `C'` and relative to the points already
sent into `skeletonLT C' (k + 1)`, to a map into `skeletonLT C' (k + 1)`. -/
theorem exists_compress (k : ℕ) (b : C(Fin k → I, Y)) (hb : ∀ x, b x ∈ C') :
    ∃ b' : C(Fin k → I, Y), ∃ H : b.HomotopyRel b'
        {x | b x ∈ (skeletonLT C' ((k + 1 : ℕ) : ℕ∞) : Set Y)},
      (∀ p, H p ∈ C') ∧ ∀ x, b' x ∈ (skeletonLT C' ((k + 1 : ℕ) : ℕ∞) : Set Y) := by
  set S' : Set Y := (skeletonLT C' ((k + 1 : ℕ) : ℕ∞) : Set Y) with hS'
  have hskC : ∀ n : ℕ∞, (skeletonLT C' n : Set Y) ⊆ C' := fun n => (skeletonLT C' n).subset_complex
  have claim : ∀ M : ℕ, k + 1 ≤ M → ∀ b : C(Fin k → I, Y),
      (∀ x, b x ∈ (skeletonLT C' (M : ℕ∞) : Set Y)) →
      ∃ b' : C(Fin k → I, Y), ∃ H : b.HomotopyRel b' {x | b x ∈ S'},
        (∀ p, H p ∈ C') ∧ ∀ x, b' x ∈ S' := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      intro b hb
      exact ⟨b, ContinuousMap.HomotopyRel.refl b _, fun p => hskC _ (hb p.2), hb⟩
    | succ M hM ih =>
      have hkM : k < M := hM
      have hSM : ∀ e : cell C' M, Disjoint S' (openCell M e) := fun e =>
        disjoint_skeletonLT_openCell (by exact_mod_cast hM)
      have inner : ∀ J : Finset (cell C' M), ∀ b : C(Fin k → I, Y),
          (∀ x, b x ∈ (skeletonLT C' (M : ℕ∞) : Set Y) ∪ ⋃ e ∈ J, openCell M e) →
          ∃ b' : C(Fin k → I, Y), ∃ H : b.HomotopyRel b' {x | b x ∈ S'},
            (∀ p, H p ∈ C') ∧ ∀ x, b' x ∈ S' := by
        classical
        intro J
        induction J using Finset.induction_on with
        | empty =>
          intro b hb
          exact ih b fun x => by simpa using hb x
        | insert e J heJ ihJ =>
          intro b hb
          set R : Set Y := (skeletonLT C' (M : ℕ∞) : Set Y) ∪ ⋃ e' ∈ J, closedCell M e' with hR_def
          have hR : IsClosed R := (skeletonLT C' (M : ℕ∞)).closed.union
            (J.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedCell)
          have hRC : R ⊆ C' := union_subset (hskC _)
            (iUnion₂_subset fun e' _ => closedCell_subset_complex M e')
          have hRe : Disjoint R (openCell M e) := by
            refine disjoint_union_left.2 ⟨disjoint_skeletonLT_openCell le_rfl, ?_⟩
            refine disjoint_iUnion₂_left.2 fun e' he' => ?_
            rw [← cellFrontier_union_openCell_eq_closedCell]
            refine disjoint_union_left.2 ⟨(disjoint_skeletonLT_openCell le_rfl).mono_left
              (cellFrontier_subset_skeletonLT M e'), disjoint_openCell_of_ne fun h => ?_⟩
            have := eq_of_heq (Sigma.mk.inj h).2
            subst this
            exact heJ he'
          have hbR : ∀ x, b x ∈ R ∪ openCell M e := by
            intro x
            rcases hb x with h | h
            · exact Or.inl (Or.inl h)
            · obtain ⟨e', he', hx⟩ := mem_iUnion₂.1 h
              rcases Finset.mem_insert.1 he' with rfl | he'
              · exact Or.inr hx
              · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨e', he', openCell_subset_closedCell _ _ hx⟩))
          obtain ⟨b₁, H₁, hH₁, hb₁⟩ := exists_pushOff hkM e hR hRe b hbR
          have hb₁' : ∀ x, b₁ x ∈ (skeletonLT C' (M : ℕ∞) : Set Y) ∪ ⋃ e' ∈ J, openCell M e' := by
            intro x
            rcases hb₁ x with (h | h) | h
            · exact Or.inl h
            · obtain ⟨e', he', hx⟩ := mem_iUnion₂.1 h
              rw [← cellFrontier_union_openCell_eq_closedCell] at hx
              rcases hx with hx | hx
              · exact Or.inl (cellFrontier_subset_skeletonLT M e' hx)
              · exact Or.inr (mem_iUnion₂.2 ⟨e', he', hx⟩)
            · exact Or.inl (cellFrontier_subset_skeletonLT M e h)
          obtain ⟨b₂, H₂, hH₂, hb₂⟩ := ihJ b₁ hb₁'
          have hsub1 : {x | b x ∈ S'} ⊆ {x | b x ∉ openCell M e} := fun x hx h =>
            (hSM e).notMem_of_mem_left hx h
          have hsub2 : {x | b x ∈ S'} ⊆ {x | b₁ x ∈ S'} := fun x hx => by
            have : b₁ x = b x := (H₁.apply_one x).symm.trans (H₁.eq_fst 1 (hsub1 hx))
            show b₁ x ∈ S'
            rw [this]
            exact hx
          refine ⟨b₂, (homotopyRelMono H₁ hsub1).trans (homotopyRelMono H₂ hsub2),
            homotopyRel_trans_mem _ _ (fun p => ?_) (fun p => ?_), hb₂⟩
          · rw [homotopyRelMono_apply]
            rcases hH₁ p with h | h
            · exact hRC h
            · exact closedCell_subset_complex M e h
          · rw [homotopyRelMono_apply]
            exact hH₂ p
      intro b hb
      obtain ⟨J, hJ⟩ := exists_finset_of_subset_skeletonLT_succ (C := C')
        (isCompact_range b.continuous) M (range_subset_iff.2 hb)
      exact inner J b fun x => hJ ⟨x, rfl⟩
  obtain ⟨N, hN⟩ := exists_subset_skeletonLT_of_isCompact (C := C')
    (isCompact_range b.continuous) (range_subset_iff.2 hb)
  exact claim (max N (k + 1)) (le_max_right _ _) b fun x =>
    skeletonLT_mono (C := C') (by exact_mod_cast le_max_left N (k + 1)) (hN ⟨x, rfl⟩)

end Compress


/-! ### One skeleton at a time -/

section Stage

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] {C D : Set Z} [RelCWComplex C D]
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] {C' D' : Set Y} [RelCWComplex C' D']

variable (C C') in
/-- A map `g : C → C'` is cellular up to `n` when it sends `skeletonLT C m` into
`skeletonLT C' m` for every `m ≤ n` (relative skeleta: `skeletonLT C 0` is the base). -/
def IsCellularUpTo (n : ℕ) (g : C(C, C')) : Prop :=
  ∀ m ≤ n, ∀ c : C, (c : Z) ∈ (skeletonLT C (m : ℕ∞) : Set Z) →
    (g c : Y) ∈ (skeletonLT C' (m : ℕ∞) : Set Y)

/-- **The inductive step of cellular approximation.** A map cellular up to `n` is homotopic,
relative to `skeletonLT C n`, to a map cellular up to `n + 1`: on each `n`-cell compress the
composite with the characteristic map into `skeletonLT C' (n + 1)` (`exists_compress`), glue
over `skeletonLT C (n + 1)` and extend by the homotopy extension property of the subcomplex. -/
theorem exists_cellular_stage (n : ℕ) (g : C(C, C')) (hg : IsCellularUpTo C C' n g) :
    ∃ g' : C(C, C'), IsCellularUpTo C C' (n + 1) g' ∧
      Nonempty (g.HomotopyRel g' {c : C | (c : Z) ∈ (skeletonLT C (n : ℕ∞) : Set Z)}) := by
  classical
  rcases isEmpty_or_nonempty C with hC | ⟨⟨c₀⟩⟩
  · exact ⟨g, fun _ _ c => isEmptyElim c, ⟨ContinuousMap.HomotopyRel.refl g _⟩⟩
  set S : ℕ → Set Z := fun m => (skeletonLT C (m : ℕ∞) : Set Z) with hS
  set S' : ℕ → Set Y := fun m => (skeletonLT C' (m : ℕ∞) : Set Y) with hS'
  have hSC : ∀ m, S m ⊆ C := fun m => (skeletonLT C _).subset_complex
  have hS'mono : ∀ {m l : ℕ}, m ≤ l → S' m ⊆ S' l := fun h =>
    skeletonLT_mono (C := C') (by exact_mod_cast h)
  have hSmono : ∀ {m l : ℕ}, m ≤ l → S m ⊆ S l := fun h =>
    skeletonLT_mono (C := C) (by exact_mod_cast h)
  -- the cell problems and their compressions
  let φ : cell C n → C(Fin n → I, Y) := fun j =>
    ⟨fun x => (g ⟨Serre.cellMap n j x, Serre.cellMap_mem_complex n j x⟩ : Y),
      continuous_subtype_val.comp (g.continuous.comp ((Serre.continuous_cellMap n j).subtype_mk _))⟩
  choose b' K hKC hb' using fun j => exists_compress n (φ j) fun x => (g _).2
  have hKbd : ∀ j t x, x ∈ Serre.cubeBoundary n → K j (t, x) = φ j x := fun j t x hx =>
    (K j).eq_fst t (hS'mono n.le_succ (hg n le_rfl _ (Serre.cellMap_mem_skeletonLT j hx)))
  -- the glued homotopy on `skeletonLT C (n + 1)`
  let gext : Z → Y := fun z => if hz : z ∈ C then (g ⟨z, hz⟩ : Y) else (g c₀ : Y)
  have hgext : ∀ (z : Z) (hz : z ∈ C), gext z = g ⟨z, hz⟩ := fun z hz => dite_eq_left hz
  let F : Z × I → Y := fun q =>
    if h : ∃ (j : cell C n) (x : Fin n → I), x ∉ Serre.cubeBoundary n ∧
        Serre.cellMap n j x = q.1 then
      K h.choose (q.2, h.choose_spec.choose) else gext q.1
  have hFS : ∀ q : Z × I, q.1 ∈ S n → F q = gext q.1 := by
    intro q hq
    have : ¬ ∃ (j : cell C n) (x : Fin n → I), x ∉ Serre.cubeBoundary n ∧
        Serre.cellMap n j x = q.1 := by
      rintro ⟨j, x, hx, hjx⟩
      exact Serre.cellMap_notMem_skeletonLT j hx (hjx ▸ hq)
    simp only [F, dite_eq_right this]
  have hFM : ∀ j x t, F (Serre.cellMap n j x, t) = K j (t, x) := by
    intro j x t
    by_cases hx : x ∈ Serre.cubeBoundary n
    · rw [hFS _ (Serre.cellMap_mem_skeletonLT j hx), hKbd j t x hx,
        hgext _ (Serre.cellMap_mem_complex n j x)]
      rfl
    · have hex : ∃ (j' : cell C n) (x' : Fin n → I), x' ∉ Serre.cubeBoundary n ∧
          Serre.cellMap n j' x' = Serre.cellMap n j x := ⟨j, x, hx, rfl⟩
      have huniq : ∀ (j' : cell C n) (x' : Fin n → I), x' ∉ Serre.cubeBoundary n →
          Serre.cellMap n j' x' = Serre.cellMap n j x → K j' (t, x') = K j (t, x) := by
        intro j' x' hx' he
        obtain ⟨rfl, rfl⟩ := Serre.cellMap_inj hx hx' he
        rfl
      dsimp only [F]
      rw [dite_eq_left hex]
      exact huniq _ _ hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2
  have hFC : ∀ q, F q ∈ C' := by
    intro q
    simp only [F]
    split_ifs with h
    · exact hKC _ _
    · simp only [gext]
      split_ifs <;> exact (g _).2
  have hF0 : ∀ (z : Z) (hz : z ∈ C), F (z, 0) = g ⟨z, hz⟩ := by
    intro z hz
    by_cases h : ∃ (j : cell C n) (x : Fin n → I), x ∉ Serre.cubeBoundary n ∧
        Serre.cellMap n j x = z
    · obtain ⟨j, x, -, rfl⟩ := h
      rw [hFM, (K j).apply_zero]
      rfl
    · simp only [F, dite_eq_right h, hgext z hz]
  have hFcont : ContinuousOn F (S (n + 1) ×ˢ univ) := by
    have hgc : ContinuousOn gext C := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : C.domRestrict gext = fun z : C => (g z : Y) := funext fun z => hgext z.1 z.2
      rw [this]
      exact continuous_subtype_val.comp g.continuous
    have hFSc : ContinuousOn F (S n ×ˢ univ) :=
      ((hgc.mono (hSC n)).comp continuous_fst.continuousOn fun q hq => (mem_prod.1 hq).1).congr
        fun q hq => hFS q hq.1
    refine continuousOn_prod_of_closedCell
      (C := (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set Z)) (D := D) F ?_ ?_
    · exact hFSc.mono (prod_mono (skeletonLT C (n : ℕ∞)).base_subset subset_rfl)
    · intro m j
      obtain ⟨j, hj⟩ := j
      change ContinuousOn F (closedCell (C := C) m j ×ˢ univ)
      rcases lt_trichotomy m n with hmn | rfl | hmn
      · have hsub : closedCell m j ⊆ S n :=
          (closedCell_subset_skeletonLT m j).trans (hSmono hmn)
        exact hFSc.mono (prod_mono hsub subset_rfl)
      · refine (Serre.continuousOn_range_of_comp
          (f := fun q : (Fin m → I) × I => (Serre.cellMap m j q.1, q.2))
          (((Serre.continuous_cellMap m j).comp continuous_fst).prodMk continuous_snd) F
          ?_).mono ?_
        · have : F ∘ (fun q : (Fin m → I) × I => (Serre.cellMap m j q.1, q.2)) =
              fun q => K j (q.2, q.1) := funext fun q => hFM j q.1 q.2
          rw [this]
          exact (K j).continuous.comp (continuous_snd.prodMk continuous_fst)
        · rintro ⟨y, t⟩ ⟨hy, -⟩
          rw [← Serre.range_cellMap] at hy
          obtain ⟨x, rfl⟩ := hy
          exact ⟨(x, t), rfl⟩
      · exfalso
        have h1 : closedCell m j ⊆ S (n + 1) := Subcomplex.closedCell_subset_of_mem _ hj
        obtain ⟨y, hy⟩ := openCell_nonempty m j
        exact (disjoint_skeletonLT_openCell (C := C) (n := ((n + 1 : ℕ) : ℕ∞))
          (j := j) (by exact_mod_cast hmn)).le_bot
          ⟨h1 (openCell_subset_closedCell _ _ hy), hy⟩
  -- extension over `C`
  let E := skeletonLT C ((n + 1 : ℕ) : ℕ∞)
  let Hs : C({c : C | (c : Z) ∈ (E : Set Z)} × I, C') :=
    ⟨fun p => ⟨F (p.1.1.1, p.2), hFC _⟩, Continuous.subtype_mk (hFcont.comp_continuous
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd) fun p => ⟨p.1.2, trivial⟩) _⟩
  obtain ⟨G, hG0, hGA⟩ := hasHEP_subcomplex (C := C) E C' g Hs
    (fun a => Subtype.ext (hF0 _ a.1.2))
  have hGF : ∀ (c : C), (c : Z) ∈ S (n + 1) → ∀ t, (G (c, t) : Y) = F (c, t) :=
    fun c hc t => congrArg Subtype.val (hGA ⟨c, hc⟩ t)
  have hGg : ∀ (c : C), (c : Z) ∈ S n → ∀ t, G (c, t) = g c := by
    intro c hc t
    apply Subtype.ext
    rw [hGF c (hSmono n.le_succ hc) t, hFS (c.1, t) hc, hgext c.1 c.2]
  let g' : C(C, C') := ⟨fun c => G (c, 1), G.continuous.comp (Continuous.prodMk_left 1)⟩
  let Hm : g.HomotopyRel g' {c : C | (c : Z) ∈ (skeletonLT C (n : ℕ∞) : Set Z)} :=
    { toFun := fun p => G (p.2, p.1)
      continuous_toFun := G.continuous.comp (continuous_snd.prodMk continuous_fst)
      map_zero_left := hG0
      map_one_left := fun _ => rfl
      prop' := fun t c hc => hGg c hc t }
  refine ⟨g', fun m hm c hc => ?_, ⟨Hm⟩⟩
  rcases Nat.lt_or_eq_of_le hm with hm | rfl
  · have hmn : m ≤ n := Nat.lt_succ_iff.1 hm
    show (G (c, 1) : Y) ∈ _
    rw [hGg c (hSmono hmn hc) 1]
    exact hg m hmn c hc
  · show (G (c, 1) : Y) ∈ S' (n + 1)
    rw [hGF c hc 1]
    by_cases h : ∃ (j : cell C n) (x : Fin n → I), x ∉ Serre.cubeBoundary n ∧
        Serre.cellMap n j x = (c : Z)
    · obtain ⟨j, x, -, hjx⟩ := h
      rw [← hjx, hFM, (K j).apply_one]
      exact hb' j x
    · have hcn : (c : Z) ∈ S n := by
        have hc' : (c : Z) ∈ (skeletonLT C (n : ℕ∞) : Set Z) ∪ ⋃ j : cell C n, closedCell n j := by
          rw [skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]
          exact_mod_cast hc
        rcases hc' with hc' | hc'
        · exact hc'
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hc'
          rw [← Serre.range_cellMap] at hj
          obtain ⟨x, hx⟩ := hj
          by_cases hxb : x ∈ Serre.cubeBoundary n
          · exact hx ▸ Serre.cellMap_mem_skeletonLT j hxb
          · exact absurd ⟨j, x, hxb, hx⟩ h
      rw [hFS (c.1, 1) hcn, hgext c.1 c.2]
      exact hS'mono n.le_succ (hg n le_rfl c hcn)

end Stage


/-! ### Assembling the stages: cellular approximation -/

section Assembly

/-- The time at which the `n`-th stage homotopy starts: `1 - 2⁻ⁿ`. -/
def stageTime (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ n

theorem stageTime_nonneg (n : ℕ) : 0 ≤ stageTime n := by
  simp only [stageTime, sub_nonneg]
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem stageTime_le_one (n : ℕ) : stageTime n ≤ 1 := by
  simp only [stageTime, sub_le_self_iff]
  positivity

theorem stageTime_lt_succ (n : ℕ) : stageTime n < stageTime (n + 1) := by
  simp only [stageTime, pow_succ]
  have : 0 < (1 / 2 : ℝ) ^ n := by positivity
  linarith

theorem stageTime_succ_sub_mul (n : ℕ) : (stageTime (n + 1) - stageTime n) * 2 ^ (n + 1) = 1 := by
  simp only [stageTime, pow_succ, one_div, inv_pow]
  field_simp
  ring

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] {C D : Set Z} [RelCWComplex C D]
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] {C' D' : Set Y} [RelCWComplex C' D']

/-- **Cellular approximation** (replaces `cw-cellular-approximation-input`). Let `(C, D)` and
`(C', D')` be classical relative CW complexes (Mathlib's `RelCWComplex`) in Hausdorff ambient
spaces, and let `f : C → C'` be continuous with `f(D) ⊆ D'`. Then `f` is homotopic relative to
`D`, by an actual continuous homotopy `C × I → C'`, to a cellular map `g`: for every `n : ℕ∞`,
`g` sends the relative skeleton `skeletonLT C n` (the base `D` together with the cells of
dimension `< n`; `skeletonLT C 0 = D`) into `skeletonLT C' n`. No finiteness of cells or
dimension is assumed. -/
theorem cellular_approximation (f : C(C, C')) (hf : ∀ c : C, (c : Z) ∈ D → (f c : Y) ∈ D') :
    ∃ g : C(C, C'), (∀ (n : ℕ∞) (c : C), (c : Z) ∈ (skeletonLT C n : Set Z) →
        (g c : Y) ∈ (skeletonLT C' n : Set Y)) ∧
      Nonempty (f.HomotopyRel g {c : C | (c : Z) ∈ D}) := by
  classical
  rcases isEmpty_or_nonempty C with hC | ⟨⟨c₀⟩⟩
  · exact ⟨f, fun _ c => isEmptyElim c, ⟨ContinuousMap.HomotopyRel.refl f _⟩⟩
  set S : ℕ → Set Z := fun m => (skeletonLT C (m : ℕ∞) : Set Z) with hS
  have hSC : ∀ m, S m ⊆ C := fun m => (skeletonLT C _).subset_complex
  have hSmono : ∀ {m l : ℕ}, m ≤ l → S m ⊆ S l := fun h =>
    skeletonLT_mono (C := C) (by exact_mod_cast h)
  have hS0 : S 0 = D := by
    simp only [S, Nat.cast_zero]
    exact skeletonLT_zero_eq_base
  have hDS : ∀ n, D ⊆ S n := fun n => hS0 ▸ hSmono (Nat.zero_le n)
  have hf0 : IsCellularUpTo C C' 0 f := by
    intro m hm c hc
    obtain rfl : m = 0 := Nat.le_zero.1 hm
    have hcD : (c : Z) ∈ D := by rw [← hS0]; exact hc
    have : (skeletonLT C' ((0 : ℕ) : ℕ∞) : Set Y) = D' := by
      rw [Nat.cast_zero]
      exact skeletonLT_zero_eq_base
    rw [this]
    exact hf c hcD
  -- the stages
  choose st hst hHst using fun n (g : {g : C(C, C') // IsCellularUpTo C C' n g}) =>
    exists_cellular_stage n g.1 g.2
  let seq : (n : ℕ) → {g : C(C, C') // IsCellularUpTo C C' n g} := fun n =>
    Nat.rec ⟨f, hf0⟩ (fun n s => ⟨st n s, hst n s⟩) n
  let gs : ℕ → C(C, C') := fun n => (seq n).1
  have hgs : ∀ n, IsCellularUpTo C C' n (gs n) := fun n => (seq n).2
  let Hs : ∀ n, (gs n).HomotopyRel (gs (n + 1)) {c : C | (c : Z) ∈ S n} := fun n =>
    (hHst n (seq n)).some
  -- the concatenated homotopies
  let Kf : ℕ → I × C → C' := fun n => Nat.rec (fun p => f p.2)
    (fun n K p => if (p.1 : ℝ) ≤ stageTime n then K p else
      Hs n (StableAdams.ArithmeticFractureSquare.PathModels.projI (((p.1 : ℝ) - stageTime n) * 2 ^ (n + 1)), p.2)) n
  have hKf0 : ∀ p, Kf 0 p = f p.2 := fun _ => rfl
  have hKfs : ∀ n p, Kf (n + 1) p = if (p.1 : ℝ) ≤ stageTime n then Kf n p else
      Hs n (StableAdams.ArithmeticFractureSquare.PathModels.projI (((p.1 : ℝ) - stageTime n) * 2 ^ (n + 1)), p.2) :=
    fun _ _ => rfl
  have hP : ∀ n, Continuous (Kf n) ∧ (∀ c, Kf n (0, c) = f c) ∧
      (∀ (t : I) c, stageTime n ≤ t → Kf n (t, c) = gs n c) ∧
      (∀ (t : I) (c : C), (c : Z) ∈ D → Kf n (t, c) = f c) := by
    intro n
    induction n with
    | zero =>
      refine ⟨f.continuous.comp continuous_snd, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨hc, h0, h1, hD⟩ := ih
      have hgD : ∀ c : C, (c : Z) ∈ D → gs n c = f c := fun c hc' =>
        (h1 1 c (stageTime_le_one n)).symm.trans (hD 1 c hc')
      refine ⟨?_, fun c => ?_, fun t c ht => ?_, fun t c hc' => ?_⟩
      · have : Kf (n + 1) = fun p => if (p.1 : ℝ) ≤ stageTime n then Kf n p else
            Hs n (StableAdams.ArithmeticFractureSquare.PathModels.projI (((p.1 : ℝ) - stageTime n) * 2 ^ (n + 1)), p.2) :=
          funext (hKfs n)
        rw [this]
        refine Continuous.if_le hc ((Hs n).continuous.comp (Continuous.prodMk
          (continuous_projIcc.comp (((continuous_subtype_val.comp continuous_fst).sub
            continuous_const).mul continuous_const)) continuous_snd))
          (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => ?_
        rw [h1 p.1 p.2 hp.ge, hp, sub_self, zero_mul, NDR.projI_zero, (Hs n).apply_zero]
      · rw [hKfs, ite_eq_left (by simpa using stageTime_nonneg n)]
        exact h0 c
      · have hlt : ¬ (t : ℝ) ≤ stageTime n := fun h =>
          absurd (lt_of_lt_of_le (stageTime_lt_succ n) ht) (not_lt.2 h)
        rw [hKfs, ite_eq_right hlt]
        have h1' : 1 ≤ ((t : ℝ) - stageTime n) * 2 ^ (n + 1) := by
          rw [← stageTime_succ_sub_mul n]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        rw [Telescope.projI_of_one_le h1', (Hs n).apply_one]
      · rw [hKfs]
        split_ifs
        · exact hD t c hc'
        · rw [(Hs n).eq_fst _ (hDS n hc')]
          exact hgD c hc'
  have hstab : ∀ n (t : I) (c : C), (c : Z) ∈ S n → Kf (n + 1) (t, c) = Kf n (t, c) := by
    intro n t c hc
    rw [hKfs]
    split_ifs with ht
    · rfl
    · rw [(Hs n).eq_fst _ hc, (hP n).2.2.1 t c (le_of_lt (not_le.1 ht))]
  have hstab' : ∀ n k (t : I) (c : C), (c : Z) ∈ S n → Kf (n + k) (t, c) = Kf n (t, c) := by
    intro n k t c hc
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, hstab (n + k) t c (hSmono (Nat.le_add_right n k) hc), ih]
  have hex : ∀ c : C, ∃ n, (c : Z) ∈ S n := fun c => by
    have : (c : Z) ∈ ⋃ n : ℕ, (skeletonLT C n : Set Z) := by
      rw [iUnion_skeletonLT_eq_complex]
      exact c.2
    exact mem_iUnion.1 this
  let K : I × C → C' := fun p => Kf (Nat.find (hex p.2)) p
  have hK : ∀ n (p : I × C), (p.2 : Z) ∈ S n → K p = Kf n p := by
    intro n p hp
    have hle := Nat.find_min' (hex p.2) hp
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    show Kf (Nat.find (hex p.2)) p = Kf n p
    rw [hk, hstab' _ k p.1 p.2 (Nat.find_spec (hex p.2))]
  -- continuity, tested on the base and the closed cells
  let K' : Z × I → C' := fun q => if hz : q.1 ∈ C then K (q.2, ⟨q.1, hz⟩) else f c₀
  have hK'S : ∀ n (W : Set Z), W ⊆ S n → ContinuousOn K' (W ×ˢ univ) := by
    intro n W hW
    rw [continuousOn_iff_continuous_domRestrict]
    have : (W ×ˢ (univ : Set I)).domRestrict K' =
        fun w => Kf n (w.1.2, ⟨w.1.1, hSC n (hW w.2.1)⟩) := by
      funext w
      simp only [Set.domRestrict_apply, K', dite_eq_left (hSC n (hW w.2.1))]
      exact hK n _ (hW w.2.1)
    rw [this]
    exact (hP n).1.comp ((continuous_snd.comp continuous_subtype_val).prodMk
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _))
  have hK'c : ContinuousOn K' (C ×ˢ univ) :=
    continuousOn_prod_of_closedCell K' (hK'S 0 D (hS0 ▸ subset_rfl)) fun m j =>
      hK'S (m + 1) _ (by simpa [S] using closedCell_subset_skeletonLT m j)
  have hKc : Continuous K := by
    have : K = fun p : I × C => K' ((p.2 : Z), p.1) := by
      funext p
      simp only [K', dite_eq_left p.2.2]
    rw [this]
    exact hK'c.comp_continuous ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
      fun p => ⟨p.2.2, trivial⟩
  let g : C(C, C') := ⟨fun c => K (1, c), hKc.comp (Continuous.prodMk_right 1)⟩
  have hK0 : ∀ c, K (0, c) = f c := fun c => by
    obtain ⟨N, hN⟩ := hex c
    rw [hK N (0, c) hN]
    exact (hP N).2.1 c
  have hKD : ∀ (t : I) (c : C), c ∈ {c : C | (c : Z) ∈ D} → K (t, c) = f c := fun t c hc => by
    rw [hK 0 (t, c) (hS0 ▸ hc)]
    rfl
  let Hm : f.HomotopyRel g {c : C | (c : Z) ∈ D} :=
    { toFun := K
      continuous_toFun := hKc
      map_zero_left := hK0
      map_one_left := fun _ => rfl
      prop' := hKD }
  refine ⟨g, fun n c hc => ?_, ⟨Hm⟩⟩
  induction n using ENat.recTopCoe with
  | top =>
    rw [skeletonLT_top]
    exact (g c).2
  | coe m =>
    obtain ⟨N, hN⟩ := hex c
    show (K (1, c)).1 ∈ _
    rw [hK (max m N) (1, c) (hSmono (le_max_right m N) hN),
      (hP (max m N)).2.2.1 1 c (stageTime_le_one _)]
    exact hgs (max m N) m (le_max_left m N) c hc

/-- **Ordinary cellular approximation** (the empty-base case). Every continuous map between CW
complexes in Hausdorff ambient spaces is homotopic to a cellular map. -/
theorem cellular_approximation_cw {Z : Type u} [TopologicalSpace Z] [T2Space Z] {C : Set Z}
    [CWComplex C] {Y : Type v} [TopologicalSpace Y] [T2Space Y] {C' : Set Y} [CWComplex C']
    (f : C(C, C')) :
    ∃ g : C(C, C'), (∀ (n : ℕ∞) (c : C), (c : Z) ∈ (skeletonLT C n : Set Z) →
        (g c : Y) ∈ (skeletonLT C' n : Set Y)) ∧ Nonempty (f.Homotopy g) := by
  obtain ⟨g, hg, ⟨H⟩⟩ := cellular_approximation (C := C) (D := ∅) (C' := C') (D' := ∅) f
    fun _ h => absurd h (notMem_empty _)
  exact ⟨g, hg, ⟨H.toHomotopy⟩⟩

end Assembly

end StableAdams.ArithmeticFractureSquare.CWHEP
