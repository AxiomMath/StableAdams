module

public import StableAdams.Topology.CWComplex.Classical.ZeroCellRefinement
public import StableAdams.Topology.CWComplex.Attachment.HighCellConnectivity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.CWComplex.Attachment.Skeleton
import StableAdams.Topology.CWComplex.Classical.Cylinder
import StableAdams.Topology.CWComplex.CellularApproximation.Relative

@[expose] public section

/-!
# The CW structure of a disk attachment along range-cellular maps

The actual pushout
`K = W ∪_{a'} ⊔ D^d` is a Hausdorff CW complex: each disk boundary lands in the required skeleton,
its compact image has finite cell support, and the characteristic quotient has the CW weak
topology.

For a Hausdorff CW complex `W` (Mathlib's classical `CWComplex` structured on `univ`) and a family
`a i : S^{n_i - 1} → W` with `range (a i) ⊆ skeletonLT W (n i)`, the actual quotient
`DiskAttach n a` carries the CW structure `diskAttachCW` (on `univ`) whose `m`-cells are the
`m`-cells of `W` (pushed along the base inclusion) and the new disks of dimension `m`. Zero-cells
(`n i = 0`) are allowed; no finiteness is assumed.
-/

open Topology Set Metric StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.CWHEP.ZeroCell RelCWComplex

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWCat

/-! ### Clamping into the closed unit ball -/

section Clamp

/-- The coordinatewise clamp `ℝ^m → D^m` (sup norm), the identity on the closed ball. -/
def clampBall {m : ℕ} (y : Fin m → ℝ) : closedBall (0 : Fin m → ℝ) 1 :=
  ⟨fun k => max (-1) (min 1 (y k)), by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

theorem continuous_clampBall {m : ℕ} : Continuous (clampBall (m := m)) :=
  Continuous.subtype_mk (continuous_pi fun k =>
    continuous_const.max (continuous_const.min (continuous_apply k))) _

theorem clampBall_of_mem {m : ℕ} {y : Fin m → ℝ} (hy : y ∈ closedBall (0 : Fin m → ℝ) 1) :
    (clampBall y : Fin m → ℝ) = y := by
  funext k
  have h : |y k| ≤ 1 := by
    have := (norm_le_pi_norm y k).trans (mem_closedBall_zero_iff.1 hy)
    rwa [Real.norm_eq_abs] at this
  rw [abs_le] at h
  change max (-1) (min 1 (y k)) = y k
  rw [min_eq_right h.2, max_eq_right h.1]

theorem clampBall_val {m : ℕ} (b : closedBall (0 : Fin m → ℝ) 1) : clampBall (b : Fin m → ℝ) = b :=
  Subtype.ext (clampBall_of_mem b.2)

end Clamp

/-! ### The cells -/

section Cells

variable {W : Type u} [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)]
  {ι : Type u} {n : ι → ℕ} (a : ∀ i, C(sphere (0 : Fin (n i) → ℝ) 1, W))

instance instT2SpaceDiskAttach : T2Space (DiskAttach n a) :=
  (diskAttach_props.{u, u, 0} n a).2.2.2.1 inferInstance

omit [T2Space W] [CWComplex (univ : Set W)] in
theorem diskBase_injective : Function.Injective (diskBase a) :=
  (diskAttach_props.{u, u, 0} n a).1.injective

variable (W n) in
/-- The `m`-cells of the attachment: the `m`-cells of `W` and the new `m`-disks. -/
abbrev KCell (m : ℕ) : Type u := cell (univ : Set W) m ⊕ {i : ι // n i = m}

/-- The characteristic map of a new disk, extended to `ℝ^{n_i}` by clamping. -/
def newFun (i : ι) : (Fin (n i) → ℝ) → DiskAttach n a := fun y => diskCell a i (clampBall y)

omit [T2Space W] [CWComplex (univ : Set W)] in
theorem continuous_newFun (i : ι) : Continuous (newFun a i) :=
  (diskCell a i).continuous.comp continuous_clampBall

/-- The characteristic functions of the cells. -/
def kFun : (m : ℕ) → KCell W n m → (Fin m → ℝ) → DiskAttach n a
  | m, .inl j => fun y => diskBase a (map m j y)
  | _, .inr ⟨i, rfl⟩ => newFun a i

omit [T2Space W] in
theorem kFun_inl (m : ℕ) (j : cell (univ : Set W) m) (y : Fin m → ℝ) :
    kFun a m (.inl j) y = diskBase a (map m j y) := rfl

omit [T2Space W] in
theorem kFun_inr (i : ι) (y : Fin (n i) → ℝ) :
    kFun a (n i) (.inr ⟨i, rfl⟩) y = newFun a i y := rfl

omit [T2Space W] [CWComplex (univ : Set W)] in
theorem newFun_mem_range_ballMap (i : ι) {y : Fin (n i) → ℝ} (hy : y ∈ ball (0 : Fin (n i) → ℝ) 1) :
    newFun a i y ∈ range (ballMap a i) :=
  ⟨⟨y, hy⟩, by
    rw [ballMap_apply]
    exact congrArg (diskCell a i) (Subtype.ext (clampBall_of_mem (ball_subset_closedBall hy))).symm⟩

omit [T2Space W] [CWComplex (univ : Set W)] in
theorem newFun_of_mem_sphere (i : ι) {y : Fin (n i) → ℝ} (hy : y ∈ sphere (0 : Fin (n i) → ℝ) 1) :
    newFun a i y = diskBase a (a i ⟨y, hy⟩) := by
  have hc : clampBall y = ⟨y, sphere_subset_closedBall hy⟩ :=
    Subtype.ext (clampBall_of_mem (sphere_subset_closedBall hy))
  change diskCell a i (clampBall y) = _
  rw [hc]
  exact (diskCell_eq_diskBase_iff a i _ _).2 ⟨hy, rfl⟩

omit [T2Space W] [CWComplex (univ : Set W)] in
theorem newFun_image_closedBall (i : ι) :
    newFun a i '' closedBall 0 1 = range (diskCell a i) := by
  ext p
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, b.2, congrArg (diskCell a i) (clampBall_val b)⟩

omit [T2Space W] in
theorem kFun_injOn : ∀ (m : ℕ) (c : KCell W n m), InjOn (kFun a m c) (ball 0 1)
  | m, .inl j => by
      intro y hy y' hy' h
      have h' : map m j y = map m j y' := diskBase_injective a h
      exact (map m j).injOn (by rw [source_eq]; exact hy) (by rw [source_eq]; exact hy') h'
  | _, .inr ⟨i, rfl⟩ => by
      intro y hy y' hy' h
      have hlt : ‖((clampBall y : closedBall (0 : Fin (n i) → ℝ) 1) : Fin (n i) → ℝ)‖ < 1 := by
        rw [clampBall_of_mem (ball_subset_closedBall hy)]
        exact mem_ball_zero_iff.1 hy
      have := diskCell_inj a hlt h
      rw [Sigma.mk.inj_iff] at this
      have h2 := congrArg Subtype.val (eq_of_heq this.2)
      rwa [clampBall_of_mem (ball_subset_closedBall hy),
        clampBall_of_mem (ball_subset_closedBall hy')] at h2

/-- The characteristic maps of the cells, as partial equivalences. -/
def kMap (m : ℕ) (c : KCell W n m) : PartialEquiv (Fin m → ℝ) (DiskAttach n a) :=
  cellPE (kFun a m c) (kFun_injOn a m c)

omit [T2Space W] in
theorem coe_kMap (m : ℕ) (c : KCell W n m) : ⇑(kMap a m c) = kFun a m c := rfl

omit [T2Space W] in
theorem kFun_continuousOn : ∀ (m : ℕ) (c : KCell W n m),
    ContinuousOn (kFun a m c) (closedBall 0 1)
  | m, .inl j => (diskBase a).continuous.comp_continuousOn (RelCWComplex.continuousOn m j)
  | _, .inr ⟨i, rfl⟩ => (continuous_newFun a i).continuousOn

theorem kFun_disjoint : ∀ (m : ℕ) (c : KCell W n m),
    Disjoint (kFun a m c '' ball 0 1) (kFun a m c '' sphere 0 1)
  | m, .inl j => by
      have h1 : kFun a m (.inl j) = diskBase a ∘ map m j := rfl
      rw [h1, image_comp, image_comp, disjoint_image_iff (diskBase_injective a)]
      exact cw_open_disjoint_frontier (inferInstance : CWComplex (univ : Set W)) m j
  | _, .inr ⟨i, rfl⟩ => by
      rw [disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
      rw [kFun_inr, kFun_inr, newFun_of_mem_sphere a i hy'] at h
      exact diskBase_notMem_range_ballMap a i _ (h ▸ newFun_mem_range_ballMap a i hy)

theorem kMap_continuousOn_symm (m : ℕ) (c : KCell W n m) :
    ContinuousOn (kMap a m c).symm (kMap a m c).target :=
  continuousOn_cellPE_symm (kFun_injOn a m c) (kFun_continuousOn a m c) (kFun_disjoint a m c)

omit [T2Space W] in
theorem kMap_pairwiseDisjoint : (univ : Set (Σ m, KCell W n m)).PairwiseDisjoint
    (fun c => kMap a c.1 c.2 '' ball 0 1) := by
  rintro ⟨m, c⟩ - ⟨m', c'⟩ - hne
  rcases c with j | ⟨i, rfl⟩ <;> rcases c' with j' | ⟨i', rfl⟩ <;>
    rw [Function.onFun, disjoint_left] <;> rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
  · change diskBase a (map m' j' y') = diskBase a (map m j y) at h
    have h' := diskBase_injective a h
    by_cases hjj : (⟨m, j⟩ : Σ k, cell (univ : Set W) k) = ⟨m', j'⟩
    · obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1 hjj
      cases eq_of_heq hj
      exact hne rfl
    · exact (disjoint_openCell_of_ne hjj).ne_of_mem ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩ h'.symm
  · change newFun a i' y' = diskBase a (map m j y) at h
    exact diskBase_notMem_range_ballMap a i' _ (h ▸ newFun_mem_range_ballMap a i' hy')
  · change diskBase a (map m' j' y') = newFun a i y at h
    exact diskBase_notMem_range_ballMap a i _ (h.symm ▸ newFun_mem_range_ballMap a i hy)
  · change newFun a i' y' = newFun a i y at h
    have hlt : ‖((clampBall y' : closedBall (0 : Fin (n i') → ℝ) 1) : Fin (n i') → ℝ)‖ < 1 := by
      rw [clampBall_of_mem (ball_subset_closedBall hy')]
      exact mem_ball_zero_iff.1 hy'
    have := congrArg Sigma.fst (diskCell_inj a hlt h)
    simp only at this
    subst this
    exact hne rfl

variable (ha : ∀ i, range (a i) ⊆ (skeletonLT (univ : Set W) (n i : ℕ∞) : Set W))

include ha in
theorem kMap_mapsTo (m : ℕ) (c : KCell W n m) : ∃ J : Π k, Finset (KCell W n k),
    MapsTo (kMap a m c) (sphere 0 1) (⋃ (k < m) (j ∈ J k), kMap a k j '' closedBall 0 1) := by
  classical
  rcases c with j | ⟨i, rfl⟩
  · obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := (univ : Set W)) m j
    refine ⟨fun k => (I k).map ⟨Sum.inl, Sum.inl_injective⟩, fun y hy => ?_⟩
    have := hI hy
    simp only [mem_iUnion, exists_prop] at this
    obtain ⟨k, hk, j', hj', y', hy', hyy⟩ := this
    simp only [mem_iUnion, exists_prop, Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨k, hk, .inl j', ⟨j', hj', rfl⟩, y', hy', ?_⟩
    rw [coe_kMap, coe_kMap, kFun_inl, kFun_inl, hyy]
  · simp_rw [mapsTo_iff_image_subset]
    set K := range (a i)
    have hK : IsCompact K := by
      have : CompactSpace (sphere (0 : Fin (n i) → ℝ) 1) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
      exact isCompact_range (a i).continuous
    refine StableAdams.ArithmeticFractureSquare.CWCylinder.exists_finset_of_finite (fun k (j : KCell W n k) => kMap a k j '' closedBall 0 1) (n i)
      ((fun p : Σ k, cell (univ : Set W) k => (⟨p.1, .inl p.2⟩ : Σ k, KCell W n k)) ''
        (cellsMeeting (univ : Set W) K ∩ {p | p.1 < n i}))
      (((finite_cellsMeeting_of_isCompact hK).subset inter_subset_left).image _) ?_ ?_
    · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      exact hp
    · rintro _ ⟨y, hy, rfl⟩
      rw [coe_kMap, kFun_inr, newFun_of_mem_sphere a i hy]
      have hsk := ha i ⟨⟨y, hy⟩, rfl⟩
      obtain ⟨k, hk, j, hj⟩ := CWComplex.mem_skeletonLT_iff.1 hsk
      obtain ⟨y', hy', hy'x⟩ := openCell_subset_closedCell k j hj
      refine mem_biUnion ⟨⟨k, j⟩, ⟨⟨_, ⟨_, rfl⟩, hj⟩, by exact_mod_cast hk⟩, rfl⟩ ⟨y', hy', ?_⟩
      change diskBase a (map k j y') = _
      rw [hy'x]

theorem kMap_closed (A : Set (DiskAttach n a)) (_ : A ⊆ univ)
    (h : ∀ m (c : KCell W n m), IsClosed (A ∩ kMap a m c '' closedBall 0 1)) : IsClosed A := by
  refine isClosed_attach_of (Z := fun i => Fin (n i) → ℝ) (Bs := fun _ => closedBall 0 1)
    (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) a ?_ ?_
  · refine (CWComplex.closed (univ : Set W) _ (subset_univ _)).2 fun m j => ?_
    have hA := h m (.inl j)
    have e : kMap a m (.inl j) '' closedBall 0 1 = diskBase a '' closedCell m j := by
      rw [coe_kMap]
      exact image_comp (diskBase a) (map m j) _
    rw [e] at hA
    have : diskBase a ⁻¹' A ∩ closedCell m j =
        diskBase a ⁻¹' (A ∩ diskBase a '' closedCell m j) := by
      rw [preimage_inter, preimage_image_eq _ (diskBase_injective a)]
    rw [this]
    exact hA.preimage (diskBase a).continuous
  · intro i
    have hA := h (n i) (.inr ⟨i, rfl⟩)
    rw [coe_kMap, show kFun a (n i) (.inr ⟨i, rfl⟩) = newFun a i from rfl,
      newFun_image_closedBall] at hA
    have hc : IsClosed (diskCell a i ⁻¹' A) := by
      have : diskCell a i ⁻¹' A = diskCell a i ⁻¹' (A ∩ range (diskCell a i)) := by
        rw [preimage_inter, preimage_range, inter_univ]
      rw [this]
      exact hA.preimage (diskCell a i).continuous
    exact isClosed_closedBall.isClosedEmbedding_subtypeVal.isClosedMap _ hc

omit [T2Space W] in
theorem kMap_union :
    ⋃ (m : ℕ) (c : KCell W n m), kMap a m c '' closedBall 0 1 = (univ : Set (DiskAttach n a)) := by
  refine eq_univ_of_forall fun p => ?_
  rcases disk_cases a p with ⟨x, rfl⟩ | ⟨i, b, -, rfl⟩
  · have hx : x ∈ ⋃ (m : ℕ) (j : cell (univ : Set W) m), closedCell m j := by
      rw [CWComplex.union (C := (univ : Set W))]
      exact mem_univ x
    obtain ⟨m, j, y, hy, rfl⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨m, .inl j, y, hy, rfl⟩
  · refine mem_iUnion₂.2 ⟨n i, .inr ⟨i, rfl⟩, b, b.2, ?_⟩
    rw [coe_kMap, kFun_inr]
    exact congrArg (diskCell a i) (clampBall_val b)

include ha in
/-- **The CW structure of the actual disk attachment `W ∪_a ⊔ D^{n_i}`** along maps with
`range (a i) ⊆ skeletonLT W (n i)`: cells are the cells of `W` and the new disks. -/
@[instance_reducible]
def diskAttachCW : CWComplex (univ : Set (DiskAttach n a)) where
  cell := KCell W n
  map := kMap a
  source_eq _ _ := rfl
  continuousOn := kFun_continuousOn a
  continuousOn_symm := kMap_continuousOn_symm a
  pairwiseDisjoint' := kMap_pairwiseDisjoint a
  mapsTo' := kMap_mapsTo a ha
  closed' := kMap_closed a
  union' := kMap_union a

end Cells

end StableAdams.ArithmeticFractureSquare.CWCat
