module

public import StableAdams.AlgebraicTopology.Postnikov.SphereFilling
import all TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
public import Mathlib.Topology.CWComplex.Classical.Basic
import TauCeti.Topology.CWComplex.Classical.Extension

@[expose] public section

/-!
# Extensions and relative homotopies over cells with vanishing obstruction groups

Let `C` be a relative CW complex (Mathlib classical `RelCWComplex C D`, Hausdorff ambient space)
and `E` a subcomplex (which contains the base `D`).

* `homotopicRel_of_eqOn_subcomplex`: two maps `C → Y` agreeing on `E` are homotopic relative to
  `E` when every map `Sⁿ → Y` is null-homotopic for every dimension `n` of a cell outside `E`.
  The homotopy is built cell by cell: on an `n`-cell outside `E` the bottom, the top and the
  already constructed side homotopy form a map on `∂(I × Dⁿ) ≅ Sⁿ`, which is filled
  (`exists_cylinder_fill`); cells of `E` get the constant homotopy. The stages are glued over the
  skeleta by the weak topology of `I × C` (`TauCeti.exists_continuousMap_prod_skeletonLT_succ`,
  `TauCeti.exists_continuousMap_prod_complex_of_skeletonLT`).
* `homotopicRel_of_subsingleton_homotopyGroup`: the same with the hypothesis `πₙ(Y, y) = 0` for
  every `y` and every dimension `n` of a cell outside `E`.
* `homotopicRel_skeletonLT`, `exists_extension_skeletonLT`: the special case `E = skeletonLT C k`
  and the extension lemma, in homotopy-group form.

The skeletal induction and the extension lemma are those of Tau Ceti.
-/

open Metric Set Topology Topology.RelCWComplex unitInterval TauCeti
open scoped Topology Topology.Homotopy

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.PostnikovSkeleton

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  {Y : Type v} [TopologicalSpace Y]

/-- In a path-connected space the vanishing of `πᵢ` at one base point gives it at every base
point (change of base point along a path). -/
theorem subsingleton_homotopyGroup_of_pathConnected [PathConnectedSpace Y] {y₀ : Y} {i : ℕ}
    (h : Subsingleton (π_ i Y y₀)) (y : Y) : Subsingleton (π_ i Y y) :=
  (homotopyGroupEquivOfPath (N := Fin i) (PathConnectedSpace.somePath y₀ y)).symm.subsingleton

section Uniqueness

variable (E : Subcomplex C) (f g : C(C, Y))

/-- A homotopy on `I × skeletonLT C n` from `f` to `g` which is stationary on `E`. -/
def IsStageHomotopy (n : ℕ) (H : C(I × (skeletonLT C n : Set X), Y)) : Prop :=
  (∀ x : (skeletonLT C n : Set X), H (0, x) = f ⟨x, (skeletonLT C n).subset_complex x.2⟩) ∧
  (∀ x : (skeletonLT C n : Set X), H (1, x) = g ⟨x, (skeletonLT C n).subset_complex x.2⟩) ∧
  (∀ (t : I) (x : (skeletonLT C n : Set X)), (x : X) ∈ (E : Set X) →
    H (t, x) = f ⟨x, (skeletonLT C n).subset_complex x.2⟩)

variable {E f g}

/-- **The inductive step**: a stage homotopy on `skeletonLT C n` extends over the `n`-cells. -/
theorem exists_stage_succ (hY : ∀ n (j : cell C n), j ∉ E.I n → SphereFill Y n)
    (hfg : ∀ x : C, (x : X) ∈ (E : Set X) → f x = g x) {n : ℕ}
    (H : C(I × (skeletonLT C n : Set X), Y)) (hH : IsStageHomotopy E f g n H) :
    ∃ H' : C(I × (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X), Y),
      IsStageHomotopy E f g (n + 1) H' ∧
      ∀ (t : I) (x : X) (hx : x ∈ (skeletonLT C n : Set X)),
        H' (t, ⟨x, skeletonLT_mono (by exact_mod_cast n.le_succ) hx⟩) = H (t, ⟨x, hx⟩) := by
  have hcell (j : cell C n) : ∃ K : C(I × closedBall (0 : Fin n → ℝ) 1, Y),
      (∀ y, K (0, y) = f (cellMap j y)) ∧ (∀ y, K (1, y) = g (cellMap j y)) ∧
      (j ∈ E.I n → ∀ t y, K (t, y) = f (cellMap j y)) ∧
      ∀ t (y : closedBall (0 : Fin n → ℝ) 1) (hy : (y : Fin n → ℝ) ∈ sphere 0 1),
        K (t, y) = H (t, ⟨map n j y, cellFrontier_subset_skeletonLT n j ⟨y, hy, rfl⟩⟩) := by
    by_cases hj : j ∈ E.I n
    · have hmem (y : closedBall (0 : Fin n → ℝ) 1) : (cellMap j y : X) ∈ (E : Set X) := by
        rw [coe_cellMap_apply]
        exact E.closedCell_subset_of_mem hj ⟨y, y.2, rfl⟩
      refine ⟨(f.comp (cellMap j)).comp ⟨Prod.snd, continuous_snd⟩, fun y ↦ rfl,
        fun y ↦ hfg _ (hmem y), fun _ t y ↦ rfl, fun t y hy ↦ ?_⟩
      exact (hH.2.2 t ⟨map n j y, _⟩ (hmem y)).symm
    · let side : C(I × sphere (0 : Fin n → ℝ) 1, Y) :=
        H.comp ⟨fun p ↦ (p.1, ⟨map n j p.2,
            cellFrontier_subset_skeletonLT n j ⟨p.2, p.2.2, rfl⟩⟩), by
          refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
          exact ((continuousOn n j).comp_continuous continuous_subtype_val
            fun y ↦ sphere_subset_closedBall y.2).comp continuous_snd⟩
      obtain ⟨K, hK0, hK1, hKs⟩ := exists_cylinder_fill (hY n j hj) (f.comp (cellMap j))
        (g.comp (cellMap j)) side (fun s ↦ hH.1 _) (fun s ↦ hH.2.1 _)
      exact ⟨K, hK0, hK1, fun h ↦ absurd h hj, fun t y hy ↦ hKs t ⟨y, hy⟩⟩
  choose K hK0 hK1 hKE hKs using hcell
  obtain ⟨F, hFG, hFK⟩ := exists_continuousMap_prod_skeletonLT_succ (Z := I) H K hKs
  -- Every point of the new skeleton is old or lies in an open `n`-cell.
  have hcases (t : I) (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) :
      (∃ hx : (x : X) ∈ (skeletonLT C n : Set X), F (t, x) = H (t, ⟨x, hx⟩)) ∨
      ∃ (j : cell C n) (y : closedBall (0 : Fin n → ℝ) 1), ‖(y : Fin n → ℝ)‖ < 1 ∧
        map n j y = x ∧ F (t, x) = K j (t, y) := by
    obtain ⟨x, hx⟩ := x
    obtain hx' | ⟨j, y, hy, rfl⟩ := mem_skeletonLT_or_exists_map hx
    · exact .inl ⟨hx', hFG t x hx'⟩
    · exact .inr ⟨j, ⟨y, mem_closedBall_zero_iff.2 hy.le⟩, hy, rfl,
        hFK j t ⟨y, mem_closedBall_zero_iff.2 hy.le⟩⟩
  refine ⟨F, ⟨fun x ↦ ?_, fun x ↦ ?_, fun t x hxE ↦ ?_⟩, hFG⟩
  · rcases hcases 0 x with ⟨hx, h⟩ | ⟨j, y, -, hjy, h⟩
    · exact h.trans (hH.1 _)
    · rw [h, hK0]
      congr 1
      exact Subtype.ext ((coe_cellMap_apply j y).trans hjy)
  · rcases hcases 1 x with ⟨hx, h⟩ | ⟨j, y, -, hjy, h⟩
    · exact h.trans (hH.2.1 _)
    · rw [h, hK1]
      congr 1
      exact Subtype.ext ((coe_cellMap_apply j y).trans hjy)
  · rcases hcases t x with ⟨hx, h⟩ | ⟨j, y, hy, hjy, h⟩
    · exact h.trans (hH.2.2 t _ hxE)
    · have hj : j ∈ E.I n := by
        by_contra hj
        exact (E.disjoint_openCell_subcomplex_of_not_mem hj).notMem_of_mem_left
          ⟨y, mem_ball_zero_iff.2 hy, hjy⟩ hxE
      rw [h, hKE j hj]
      congr 1
      exact Subtype.ext ((coe_cellMap_apply j y).trans hjy)

variable (E f g) in
/-- The successive stage homotopies. -/
def stageSeq (hY : ∀ n (j : cell C n), j ∉ E.I n → SphereFill Y n)
    (hfg : ∀ x : C, (x : X) ∈ (E : Set X) → f x = g x) :
    (n : ℕ) → {H : C(I × (skeletonLT C n : Set X), Y) // IsStageHomotopy E f g n H}
  | 0 => ⟨f.comp ⟨fun p ↦ ⟨p.2, (skeletonLT C (0 : ℕ)).subset_complex p.2.2⟩, by fun_prop⟩, by
      refine ⟨fun x ↦ rfl, fun x ↦ hfg _ ?_, fun t x _ ↦ rfl⟩
      have hx : (x : X) ∈ D := by
        have := x.2
        simpa [skeletonLT_zero_eq_base] using this
      exact E.base_subset hx⟩
  | n + 1 => ⟨(exists_stage_succ hY hfg _ (stageSeq hY hfg n).2).choose,
      (exists_stage_succ hY hfg _ (stageSeq hY hfg n).2).choose_spec.1⟩

/-- **Relative uniqueness of extensions, general form.** Two maps `C → Y` agreeing on a
subcomplex `E` are homotopic relative to `E` if every map `Sⁿ → Y` is null-homotopic for every
dimension `n` of a cell outside `E`. -/
theorem homotopicRel_of_eqOn_subcomplex (E : Subcomplex C)
    (hY : ∀ n (j : cell C n), j ∉ E.I n → SphereFill Y n) {f g : C(C, Y)}
    (hfg : ∀ x : C, (x : X) ∈ (E : Set X) → f x = g x) :
    f.HomotopicRel g {x : C | (x : X) ∈ (E : Set X)} := by
  obtain ⟨G, hG⟩ := exists_continuousMap_prod_complex_of_skeletonLT (C := C) (Z := I) (k := 0)
    (fun m ↦ (stageSeq E f g hY hfg m).1.comp
      ⟨fun p : I × (skeletonLT C ((0 + m : ℕ) : ℕ∞) : Set X) ↦
        (p.1, ⟨p.2, by simpa using p.2.2⟩), by fun_prop⟩)
    fun m t x hx ↦ (exists_stage_succ hY hfg _ (stageSeq E f g hY hfg m).2).choose_spec.2 t x
      (by simpa using hx)
  have hG' (t : I) (x : C) : ∃ (m : ℕ) (hm : (x : X) ∈ (skeletonLT C m : Set X)),
      G (t, x) = (stageSeq E f g hY hfg m).1 (t, ⟨x, hm⟩) := by
    obtain ⟨m, hm⟩ := exists_mem_skeletonLT_add 0 x.2
    exact ⟨m, by simpa using hm, hG m t x hm⟩
  refine ⟨⟨⟨G, fun x ↦ ?_, fun x ↦ ?_⟩, fun t x hx ↦ ?_⟩⟩
  · obtain ⟨m, hm, h⟩ := hG' 0 x
    exact h.trans ((stageSeq E f g hY hfg m).2.1 _)
  · obtain ⟨m, hm, h⟩ := hG' 1 x
    exact h.trans ((stageSeq E f g hY hfg m).2.2.1 _)
  · obtain ⟨m, hm, h⟩ := hG' t x
    exact h.trans ((stageSeq E f g hY hfg m).2.2.2 t _ hx)

/-- **Relative uniqueness, homotopy-group form.** Two maps `C → Y` agreeing on a subcomplex `E`
are homotopic relative to `E` if `πₙ(Y, y)` vanishes at every base point for every dimension `n`
of a cell outside `E`. -/
theorem homotopicRel_of_subsingleton_homotopyGroup (E : Subcomplex C)
    (hY : ∀ n (j : cell C n), j ∉ E.I n → ∀ y : Y, Subsingleton (π_ n Y y)) {f g : C(C, Y)}
    (hfg : ∀ x : C, (x : X) ∈ (E : Set X) → f x = g x) :
    f.HomotopicRel g {x : C | (x : X) ∈ (E : Set X)} :=
  homotopicRel_of_eqOn_subcomplex E (fun n j hj ↦ sphereFill_of_subsingleton n (hY n j hj)) hfg

/-- **Relative uniqueness over a skeleton.** Two maps `C → Y` agreeing on `skeletonLT C k` are
homotopic relative to `skeletonLT C k` if `πₙ(Y, y) = 0` at every `y` for every `n ≥ k` such that
`C` has `n`-cells. -/
theorem homotopicRel_skeletonLT (k : ℕ)
    (hY : ∀ n, k ≤ n → Nonempty (cell C n) → ∀ y : Y, Subsingleton (π_ n Y y))
    {f g : C(C, Y)} (hfg : ∀ x : C, (x : X) ∈ (skeletonLT C k : Set X) → f x = g x) :
    f.HomotopicRel g {x : C | (x : X) ∈ (skeletonLT C k : Set X)} := by
  refine homotopicRel_of_subsingleton_homotopyGroup (skeletonLT C k) (fun n j hj ↦ ?_) hfg
  refine hY n ?_ ⟨j⟩
  by_contra h
  exact hj (by simpa only [RelCWComplex.skeletonLT_I, mem_ofPred_eq, Nat.cast_lt] using
    (not_le.1 h))

end Uniqueness

/-- **The extension lemma over a skeleton, homotopy-group form.** For `k ≥ 1`, a map out of
`skeletonLT C k` extends over `C` if `π_d(Y, y) = 0` at every `y` for every `d` with `k ≤ d + 1`
such that `C` has `(d + 1)`-cells. The extension equals the given map on the skeleton. -/
theorem exists_extension_skeletonLT {k : ℕ} (hk : 0 < k)
    (hY : ∀ d, k ≤ d + 1 → Nonempty (cell C (d + 1)) → ∀ y : Y, Subsingleton (π_ d Y y))
    (f : C((skeletonLT C k : Set X), Y)) :
    ∃ F : C(C, Y), ∀ x : (skeletonLT C k : Set X),
      F ⟨x, (skeletonLT C k).subset_complex x.2⟩ = f x := by
  refine exists_extension_skeletonLT_of_nullhomotopic k (fun n hn hne g ↦ ?_) f
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  exact sphereFill_of_subsingleton d (hY d hn hne) g

end StableAdams.ArithmeticFractureSquare.PostnikovSkeleton
