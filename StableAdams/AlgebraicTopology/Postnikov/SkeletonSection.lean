module

public import TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups
public import StableAdams.AlgebraicTopology.Postnikov.ObstructionFreeExtension
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Finite Postnikov sections of a CW complex from its skeleta

Let `Z` (here `X : Type u`) be a pointed, path-connected, Hausdorff CW complex (Mathlib's classical
`CWComplex (univ : Set X)`) whose base point `x₀` is a zero-cell, and let `m ≥ 1`. Put
`S_m = Z^{m+1} = skeletonLT univ (m + 2)` (classical indexing: the `d`-skeleton is
`skeletonLT (d + 1)`), and `Q_m = T_{m+1} S_m = TauCeti.killHomotopyGroups (m + 1) S_m x₀`, the
actual colimit of the Tau Ceti killing tower. Then:

* `v m x₀ hx₀ : C(X, Q m x₀ hx₀)` restricts to the killing inclusion on `S_m` (`v_apply_of_mem`)
  and is bijective on `πᵢ` at `x₀` for `i ≤ m` (`bijective_homotopyGroupMap_v`);
* `Q_m` is Hausdorff, path connected, a CW complex (`qCW`, the Tau Ceti CW structure on the
  colimit of the tower; its hypothesis that `S_m` has no cells above dimension `m + 1` is
  discharged by `isEmpty_cell_subtypeCW`), with `πᵢ(Q_m, q) = 0` for `i > m` at every `q`;
* `homotopicRel_of_postnikov`: if `Y` is path connected with `πᵢ Y = 0` for `i > m`, two maps
  `Z → Y` agreeing on `S_m` are homotopic relative to `S_m`, and more generally
  (`homotopicRel_of_eqOn_subcomplex_univ`, and `homotopicRel_of_subsingleton_homotopyGroup` for
  relative CW complexes) two maps agreeing on a subcomplex are homotopic relative to it whenever
  `π_d Y` vanishes in every dimension `d` of a cell outside the subcomplex.

The extension `v` over `Z` is obtained from `exists_extension_skeletonLT`. The killing tower and its
CW structure are adapted from Tau Ceti, revision `da4d8dc`.
-/

open Metric Set Topology Topology.RelCWComplex unitInterval TauCeti CategoryTheory
open scoped Topology Topology.Homotopy

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.PostnikovSkeleton

/-! ### A CW complex in an ambient space as a CW complex on its whole subtype

Compare `StableAdams.ArithmeticFractureSquare.CWHEP.Whisker.subtypeCW`. -/

section Subtype

variable {Z : Type u} [TopologicalSpace Z] (A : Set Z) [CWComplex A]

/-- The characteristic map of a cell of `A`, as a partial equivalence into the subtype `A`,
extended outside the closed ball by clamping. -/
def subMap (n : ℕ) (i : Topology.CWComplex.cell A n) : PartialEquiv (Fin n → ℝ) A where
  toFun y := ⟨Topology.CWComplex.map n i (clampBall y),
    RelCWComplex.closedCell_subset_complex (C := A) n i ⟨_, (clampBall y).2, rfl⟩⟩
  invFun z := (Topology.CWComplex.map n i).symm z
  source := ball 0 1
  target := Subtype.val ⁻¹' (Topology.CWComplex.map n i).target
  map_source' y hy := by
    rw [mem_preimage]
    change Topology.CWComplex.map n i (clampBall y : Fin n → ℝ) ∈
      (Topology.CWComplex.map n i).target
    rw [clampBall_of_mem (ball_subset_closedBall hy)]
    exact (Topology.CWComplex.map n i).map_source
      (by rw [Topology.CWComplex.source_eq]; exact hy)
  map_target' z hz := by
    have := (Topology.CWComplex.map n i).map_target hz
    rwa [Topology.CWComplex.source_eq] at this
  left_inv' y hy := by
    change (Topology.CWComplex.map n i).symm
      (Topology.CWComplex.map n i (clampBall y : Fin n → ℝ)) = y
    rw [clampBall_of_mem (ball_subset_closedBall hy)]
    exact (Topology.CWComplex.map n i).left_inv
      (by rw [Topology.CWComplex.source_eq]; exact hy)
  right_inv' z hz := by
    have hb : (Topology.CWComplex.map n i).symm z ∈ ball (0 : Fin n → ℝ) 1 := by
      have := (Topology.CWComplex.map n i).map_target hz
      rwa [Topology.CWComplex.source_eq] at this
    apply Subtype.ext
    change Topology.CWComplex.map n i
      (clampBall ((Topology.CWComplex.map n i).symm z) : Fin n → ℝ) = z
    rw [clampBall_of_mem (ball_subset_closedBall hb)]
    exact (Topology.CWComplex.map n i).right_inv hz

theorem subMap_val (n : ℕ) (i : Topology.CWComplex.cell A n) {y : Fin n → ℝ}
    (hy : y ∈ closedBall (0 : Fin n → ℝ) 1) :
    ((subMap A n i y : A) : Z) = Topology.CWComplex.map n i y := by
  change Topology.CWComplex.map n i (clampBall y : Fin n → ℝ) = _
  rw [clampBall_of_mem hy]

theorem image_subMap (n : ℕ) (i : Topology.CWComplex.cell A n) {s : Set (Fin n → ℝ)}
    (hs : s ⊆ closedBall (0 : Fin n → ℝ) 1) :
    Subtype.val '' (subMap A n i '' s) = Topology.CWComplex.map n i '' s := by
  rw [image_image]
  exact image_congr fun y hy => subMap_val A n i (hs hy)

variable [T2Space Z]

/-- **The CW structure of `A` on the whole subtype `A`**: the same cells, with characteristic
maps corestricted to `A`. -/
@[instance_reducible]
def subtypeCW : CWComplex (univ : Set A) where
  cell := Topology.CWComplex.cell A
  map := subMap A
  source_eq _ _ := rfl
  continuousOn n i := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (Topology.CWComplex.continuousOn n i).comp_continuous
      (continuous_subtype_val.comp continuous_clampBall) fun y => (clampBall y).2
  continuousOn_symm n i :=
    (Topology.CWComplex.continuousOn_symm n i).comp continuous_subtype_val.continuousOn
      fun _ hz => hz
  pairwiseDisjoint' := by
    intro a _ b _ hab
    have h := Topology.CWComplex.pairwiseDisjoint' (C := A) (mem_univ a) (mem_univ b) hab
    simp only [Function.onFun] at h ⊢
    rw [← image_subMap A a.1 a.2 ball_subset_closedBall,
      ← image_subMap A b.1 b.2 ball_subset_closedBall] at h
    exact (disjoint_image_iff Subtype.val_injective).1 h
  mapsTo' n i := by
    obtain ⟨Is, hIs⟩ := Topology.CWComplex.mapsTo' (C := A) n i
    refine ⟨Is, fun y hy => ?_⟩
    have h := hIs hy
    simp only [mem_iUnion] at h ⊢
    obtain ⟨m, hm, j, hj, z, hz, hzy⟩ := h
    refine ⟨m, hm, j, hj, z, hz, Subtype.ext ?_⟩
    rw [subMap_val A m j hz, subMap_val A n i (sphere_subset_closedBall hy), hzy]
  closed' B _ hB := by
    have hA : IsClosed A := RelCWComplex.isClosed (C := A)
    rw [hA.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed]
    refine Topology.CWComplex.closed' (C := A) _ (Subtype.coe_image_subset A B) fun n j => ?_
    rw [← image_subMap A n j subset_rfl, ← image_inter Subtype.val_injective]
    exact hA.isClosedEmbedding_subtypeVal.isClosedMap _ (hB n j)
  union' := by
    apply Subtype.val_injective.image_injective
    simp_rw [image_iUnion]
    rw [image_univ, Subtype.range_coe]
    simp_rw [image_subMap A _ _ subset_rfl]
    exact Topology.CWComplex.union' (C := A)

/-- The cells of `subtypeCW A` are the cells of `A`. -/
theorem subtypeCW_cell (n : ℕ) :
    letI := subtypeCW A
    cell (univ : Set A) n = Topology.CWComplex.cell A n :=
  rfl

end Subtype

/-! ### Transport of relative homotopies along a homeomorphism -/

theorem homotopicRel_of_comp_homeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {Y : Type*} [TopologicalSpace Y] (e : A ≃ₜ B) {f g : C(B, Y)} {T : Set B}
    (h : (f.comp ⟨e, e.continuous⟩).HomotopicRel (g.comp ⟨e, e.continuous⟩) (e ⁻¹' T)) :
    f.HomotopicRel g T := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨⟨fun p ↦ H (p.1, e.symm p.2), by fun_prop⟩, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun t x hx ↦ ?_⟩⟩
  · simp
  · simp
  · have := H.eq_fst t (x := e.symm x) (by simpa using hx)
    simpa using this

/-! ### The skeleton `S_m`, the section `Q_m` and the map `v_m` -/

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

variable (X) in
/-- `S_m = Z^{m+1}`, the `(m + 1)`-skeleton, i.e. `skeletonLT univ (m + 2)`. -/
abbrev S (m : ℕ) : Set X := (skeletonLT (univ : Set X) ((m + 2 : ℕ) : ℕ∞) : Set X)

/-- A zero-cell lies in every `S_m`. -/
theorem mem_S_of_zero_cell (m : ℕ) {x₀ : X}
    (hx₀ : ∃ j : cell (univ : Set X) 0, map 0 j 0 = x₀) : x₀ ∈ S X m := by
  obtain ⟨j, rfl⟩ := hx₀
  refine skeletonLT_mono (by exact_mod_cast (show 1 ≤ m + 2 by omega))
    (closedCell_subset_skeletonLT 0 j ⟨0, by simp, rfl⟩)

theorem skeletonLT_succ_eq_S (m : ℕ) :
    (skeletonLT (univ : Set X) ((m + 1 : ℕ) + 1) : Set X) = S X m := by
  congr 2

/-- `S_m` with its CW structure on the whole subtype has no cells above dimension `m + 1`. -/
theorem isEmpty_cell_subtypeCW (m : ℕ) (k : ℕ) (hk : m + 1 < k) :
    letI := subtypeCW (S X m)
    IsEmpty (cell (univ : Set (S X m)) k) :=
  ⟨fun j ↦ by
    have := j.2
    simp only [RelCWComplex.skeletonLT_I, mem_ofPred_eq, Nat.cast_lt] at this
    omega⟩

/-- `S_m` is path connected: the inclusion of the `(m + 1)`-skeleton is bijective on path
components. -/
theorem pathConnectedSpace_S [PathConnectedSpace X] (m : ℕ) {x₀ : X} (hx₀ : x₀ ∈ S X m) :
    PathConnectedSpace (S X m) := by
  refine ⟨⟨⟨x₀, hx₀⟩⟩, fun a b ↦ ?_⟩
  have hab : Joined (ContinuousMap.inclusion (subset_univ (S X m)) a)
      (ContinuousMap.inclusion (subset_univ (S X m)) b) :=
    ((PathConnectedSpace.joined (a : X) (b : X)).map
      (Homeomorph.Set.univ X).symm.continuous :)
  exact (joined_skeletonLT_iff (C := (univ : Set X)) (n := m + 1) (by omega)
    (skeletonLT_succ_eq_S m) (subset_univ _)).1 hab

variable (m : ℕ) (x₀ : X) (hx₀ : x₀ ∈ S X m)

/-- `Q_m = T_{m+1} S_m`, the colimit of the Tau Ceti tower killing the homotopy groups of `S_m`
at `x₀` from dimension `m + 1` on. -/
abbrev Q : TopCat.{u} := killHomotopyGroups (m + 1) (TopCat.of (S X m)) ⟨x₀, hx₀⟩

/-- The killing inclusion `S_m → Q_m`. -/
abbrev kill : TopCat.of (S X m) ⟶ Q m x₀ hx₀ :=
  killHomotopyGroupsIncl (m + 1) (TopCat.of (S X m)) ⟨x₀, hx₀⟩

instance instT2SpaceQ : T2Space (Q m x₀ hx₀) :=
  instT2SpaceKillHomotopyGroups (m + 1) (TopCat.of (S X m)) ⟨x₀, hx₀⟩

theorem pathConnectedSpace_Q [PathConnectedSpace X] : PathConnectedSpace (Q m x₀ hx₀) :=
  haveI : PathConnectedSpace (TopCat.of (S X m)) := pathConnectedSpace_S m hx₀
  instPathConnectedSpaceKillHomotopyGroups (m + 1) (TopCat.of (S X m)) ⟨x₀, hx₀⟩

/-- The CW structure on `Q_m` (Tau Ceti `killHomotopyGroupsCWComplex`; its cells are those of
`S_m` and those of the tower). -/
@[instance_reducible]
def qCW : CWComplex (univ : Set (Q m x₀ hx₀)) :=
  @killHomotopyGroupsCWComplex (m + 1) _ (TopCat.of (S X m)) ⟨x₀, hx₀⟩ _
    (subtypeCW (S X m)) (isEmpty_cell_subtypeCW m)

/-- `πᵢ(Q_m, q) = 0` for `i > m`, at every base point `q`. -/
theorem subsingleton_homotopyGroup_Q [PathConnectedSpace X] (q : Q m x₀ hx₀) {i : ℕ}
    (hi : m < i) : Subsingleton (π_ i (Q m x₀ hx₀) q) := by
  have := pathConnectedSpace_Q m x₀ hx₀
  exact subsingleton_homotopyGroup_of_pathConnected
    (subsingleton_homotopyGroup_killHomotopyGroups (m + 1) (TopCat.of (S X m)) ⟨x₀, hx₀⟩
      (k := i) (by omega)) q

/-- The extension of the killing inclusion over `Z`. -/
theorem exists_v [PathConnectedSpace X] :
    ∃ v : C(X, Q m x₀ hx₀), ∀ x (hx : x ∈ S X m), v x = kill m x₀ hx₀ ⟨x, hx⟩ := by
  obtain ⟨F, hF⟩ := exists_extension_skeletonLT (C := (univ : Set X)) (k := m + 2) (by omega)
    (fun d hd _ q ↦ subsingleton_homotopyGroup_Q m x₀ hx₀ q (by omega))
    (kill m x₀ hx₀).hom
  exact ⟨F.comp ⟨fun x ↦ ⟨x, mem_univ x⟩, by fun_prop⟩, fun x hx ↦ hF ⟨x, hx⟩⟩

/-- `v_m : Z → Q_m`. -/
def v [PathConnectedSpace X] : C(X, Q m x₀ hx₀) := (exists_v m x₀ hx₀).choose

/-- `v_m` restricts to the killing inclusion on `S_m`. -/
theorem v_apply_of_mem [PathConnectedSpace X] (x : X) (hx : x ∈ S X m) :
    v m x₀ hx₀ x = kill m x₀ hx₀ ⟨x, hx⟩ :=
  (exists_v m x₀ hx₀).choose_spec x hx

/-- `v_m` is based. -/
theorem v_basepoint [PathConnectedSpace X] : v m x₀ hx₀ x₀ = kill m x₀ hx₀ ⟨x₀, hx₀⟩ :=
  v_apply_of_mem m x₀ hx₀ x₀ hx₀

/-- The inclusion `S_m → Z` is bijective on `πᵢ` for `i ≤ m`. -/
theorem bijective_homotopyGroupMap_S_val {i : ℕ} (hi : i ≤ m) :
    Function.Bijective (HomotopyGroup.map (N := Fin i) (x := (⟨x₀, hx₀⟩ : S X m))
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S X m, X)) rfl) := by
  have hsurj := surjective_homotopyGroupMap_skeletonLT (C := (univ : Set X)) (n := m + 1)
    (N := Fin i) (by simp; omega) (skeletonLT_succ_eq_S m) (subset_univ _) ⟨x₀, hx₀⟩
  have hinj := injective_homotopyGroupMap_skeletonLT (C := (univ : Set X)) (n := m + 1)
    (N := Fin i) (by simp; omega) (skeletonLT_succ_eq_S m) (subset_univ _) ⟨x₀, hx₀⟩
  let e := Homeomorph.Set.univ X
  have he : Function.Bijective (HomotopyGroup.map (N := Fin i)
      (x := ContinuousMap.inclusion (subset_univ (S X m)) ⟨x₀, hx₀⟩)
      ⟨e, e.continuous⟩ rfl) :=
    (HomotopyGroup.homeomorphEquivOfEq (N := Fin i) e rfl).bijective
  have hcomp := HomotopyGroup.map_comp_map_of_comp_eq (N := Fin i)
    (g := ⟨e, e.continuous⟩) (f := ContinuousMap.inclusion (subset_univ (S X m)))
    (h := (⟨Subtype.val, continuous_subtype_val⟩ : C(S X m, X))) (x := (⟨x₀, hx₀⟩ : S X m))
    (by ext; rfl) rfl rfl rfl
  have h := he.comp ⟨hinj, hsurj⟩
  rw [hcomp] at h
  exact h

/-- **`v_m` induces isomorphisms on `πᵢ` for `i ≤ m`.** -/
theorem bijective_homotopyGroupMap_v [PathConnectedSpace X] {i : ℕ} (hi : i ≤ m) :
    Function.Bijective (HomotopyGroup.map (N := Fin i) (v m x₀ hx₀) (v_basepoint m x₀ hx₀)) := by
  have hval := bijective_homotopyGroupMap_S_val m x₀ hx₀ hi
  have hkill := bijective_homotopyGroupMap_killHomotopyGroupsIncl (m + 1) (TopCat.of (S X m))
    ⟨x₀, hx₀⟩ (N := Fin i) (by simp; omega)
  have hcomp := HomotopyGroup.map_comp_map_of_comp_eq (N := Fin i)
    (g := v m x₀ hx₀) (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(S X m, X)))
    (h := (kill m x₀ hx₀).hom) (x := (⟨x₀, hx₀⟩ : S X m))
    (by ext s; exact v_apply_of_mem m x₀ hx₀ s s.2) (v_basepoint m x₀ hx₀) rfl rfl
  rw [← Function.Bijective.of_comp_iff _ hval, hcomp]
  exact hkill

/-! ### Relative uniqueness into `m`-types -/

variable {m}

/-- **Relative uniqueness, general form on `Z`.** Two maps `Z → Y` agreeing on a subcomplex `E`
are homotopic relative to `E` if `π_d(Y, y) = 0` at every `y` for every dimension `d` of a cell of
`Z` outside `E`. -/
theorem homotopicRel_of_eqOn_subcomplex_univ (E : Subcomplex (univ : Set X)) {Y : Type v}
    [TopologicalSpace Y]
    (hY : ∀ n (j : cell (univ : Set X) n), j ∉ E.I n → ∀ y : Y, Subsingleton (π_ n Y y))
    {F G : C(X, Y)} (hFG : ∀ x ∈ (E : Set X), F x = G x) :
    F.HomotopicRel G (E : Set X) := by
  let e := Homeomorph.Set.univ X
  refine homotopicRel_of_comp_homeomorph e ?_
  exact homotopicRel_of_subsingleton_homotopyGroup E hY fun x hx ↦ hFG x hx

/-- **Relative uniqueness.** If `Y` is path connected with `πᵢ(Y) = 0` for `i > m`, two maps
`Z → Y` agreeing on `S_m` are homotopic relative to `S_m`. -/
theorem homotopicRel_of_postnikov {Y : Type v} [TopologicalSpace Y] [PathConnectedSpace Y]
    (y₀ : Y) (hY : ∀ i, m < i → Subsingleton (π_ i Y y₀)) {F G : C(X, Y)}
    (hFG : ∀ x ∈ S X m, F x = G x) : F.HomotopicRel G (S X m) := by
  refine homotopicRel_of_eqOn_subcomplex_univ _ (fun n j hj y ↦ ?_) hFG
  refine subsingleton_homotopyGroup_of_pathConnected (hY n ?_) y
  by_contra h
  exact hj (by simpa only [RelCWComplex.skeletonLT_I, mem_ofPred_eq, Nat.cast_lt] using
    (show n < m + 2 by omega))

end StableAdams.ArithmeticFractureSquare.PostnikovSkeleton
