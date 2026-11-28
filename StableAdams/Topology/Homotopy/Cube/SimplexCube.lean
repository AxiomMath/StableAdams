module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# The simplex and the cube as pairs

A homeomorphism of pairs `(Δⁿ, ∂Δⁿ) ≅ (Iⁿ, ∂Iⁿ)` between the standard simplex
`stdSimplex ℝ (Fin (n + 1))` (boundary: some barycentric coordinate vanishes) and the cube
`I^(Fin n)` (boundary `Cube.boundary`), obtained from Mathlib's homeomorphism between convex bounded
bodies with nonempty interior (`exists_homeomorph_image_eq`) applied to the coordinate chart
`{x ∈ ℝⁿ | x ≥ 0, Σ x ≤ 1}` and the unit cube.

Used for the comparison of singular and cubical homotopy groups.
-/

open Set Topology

namespace StableAdams.GammaSpaceHomotopyTheory

namespace SimplexCube

variable (n : ℕ)

/-- The coordinate chart of the simplex in `ℝⁿ`. -/
def sSimp : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- The unit cube in `ℝⁿ`. -/
def tCube : Set (Fin n → ℝ) := Set.pi univ fun _ => Icc 0 1

lemma isLinearMap_sum : IsLinearMap ℝ fun x : Fin n → ℝ => ∑ i, x i :=
  ⟨fun x y => by simp [Finset.sum_add_distrib], fun c x => by simp [Finset.mul_sum]⟩

lemma isLinearMap_eval (i : Fin n) : IsLinearMap ℝ fun x : Fin n → ℝ => x i :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma sSimp_eq : sSimp n = (⋂ i, {x : Fin n → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ 1} := by
  ext x; simp [sSimp]

lemma convex_sSimp : Convex ℝ (sSimp n) := by
  rw [sSimp_eq]
  exact (convex_iInter fun i => convex_halfSpace_ge (isLinearMap_eval n i) 0).inter
    (convex_halfSpace_le (isLinearMap_sum n) 1)

lemma convex_tCube : Convex ℝ (tCube n) := convex_pi fun _ _ => convex_Icc 0 1

lemma isClosed_sSimp : IsClosed (sSimp n) := by
  rw [sSimp_eq]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

lemma isClosed_tCube : IsClosed (tCube n) := isClosed_set_pi fun _ _ => isClosed_Icc

lemma sSimp_subset_tCube : sSimp n ⊆ tCube n := by
  intro x ⟨h0, h1⟩ i _
  refine ⟨h0 i, le_trans ?_ h1⟩
  exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)

lemma isBounded_tCube : Bornology.IsBounded (tCube n) := by
  rw [tCube, pi_univ_Icc]
  exact Metric.isBounded_Icc _ _

lemma isBounded_sSimp : Bornology.IsBounded (sSimp n) :=
  (isBounded_tCube n).subset (sSimp_subset_tCube n)

lemma interior_sSimp :
    interior (sSimp n) = (⋂ i, {x : Fin n → ℝ | 0 < x i}) ∩ {x | ∑ i, x i < 1} := by
  rw [sSimp_eq, interior_inter, interior_iInter_of_finite]
  congr 1
  · refine iInter_congr fun i => ?_
    have := (isOpenMap_eval (X := fun _ : Fin n => ℝ) i).preimage_interior_eq_interior_preimage
      (continuous_apply i) (Ici 0)
    change interior ((fun x : Fin n → ℝ => x i) ⁻¹' Ici 0) = _
    rw [← this, interior_Ici]
    rfl
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · ext x; simp
    · have hsurj : Function.Surjective (isLinearMap_sum n).mk' := by
        intro c
        refine ⟨fun i => if i = ⟨0, hn⟩ then c else 0, ?_⟩
        simp [IsLinearMap.mk']
      have := (LinearMap.isOpenMap_of_finiteDimensional _ hsurj).preimage_interior_eq_interior_preimage
        ((isLinearMap_sum n).mk'.continuous_of_finiteDimensional) (Iic 1)
      change interior ((isLinearMap_sum n).mk' ⁻¹' Iic 1) = _
      rw [← this, interior_Iic]
      rfl

lemma interior_tCube : interior (tCube n) = Set.pi univ fun _ => Ioo 0 1 := by
  rw [tCube, interior_pi_set finite_univ]
  simp

lemma interior_sSimp_nonempty : (interior (sSimp n)).Nonempty := by
  rw [interior_sSimp]
  refine ⟨fun _ => 1 / (2 * (n + 1)), ?_, ?_⟩
  · simp only [mem_iInter, mem_ofPred_eq]
    intro i; positivity
  · simp only [mem_ofPred_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div]
    rw [div_lt_one (by positivity)]
    linarith

lemma interior_tCube_nonempty : (interior (tCube n)).Nonempty := by
  rw [interior_tCube]
  exact ⟨fun _ => 1 / 2, fun _ _ => ⟨by norm_num, by norm_num⟩⟩

/-- A self-homeomorphism of `ℝⁿ` carrying the simplex chart and its frontier onto the cube and its
frontier. -/
theorem exists_homeomorph :
    ∃ e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), e '' sSimp n = tCube n ∧
      e '' frontier (sSimp n) = frontier (tCube n) := by
  obtain ⟨e, -, h2, h3⟩ := exists_homeomorph_image_eq (convex_sSimp n) (interior_sSimp_nonempty n)
    (NormedSpace.isVonNBounded_of_isBounded _ (isBounded_sSimp n)) (convex_tCube n)
    (interior_tCube_nonempty n) (NormedSpace.isVonNBounded_of_isBounded _ (isBounded_tCube n))
  rw [(isClosed_sSimp n).closure_eq, (isClosed_tCube n).closure_eq] at h2
  exact ⟨e, h2, h3⟩

lemma mem_frontier_sSimp {x : Fin n → ℝ} :
    x ∈ frontier (sSimp n) ↔ x ∈ sSimp n ∧ ((∃ i, x i = 0) ∨ ∑ i, x i = 1) := by
  rw [(isClosed_sSimp n).frontier_eq, interior_sSimp]
  simp only [mem_sdiff, mem_inter_iff, mem_iInter, mem_ofPred_eq, not_and_or, not_forall, not_lt]
  constructor
  · rintro ⟨hx, h | h⟩
    · obtain ⟨i, hi⟩ := h
      exact ⟨hx, Or.inl ⟨i, le_antisymm hi (hx.1 i)⟩⟩
    · exact ⟨hx, Or.inr (le_antisymm hx.2 h)⟩
  · rintro ⟨hx, ⟨i, hi⟩ | h⟩
    · exact ⟨hx, Or.inl ⟨i, hi.le⟩⟩
    · exact ⟨hx, Or.inr h.ge⟩

lemma mem_frontier_tCube {x : Fin n → ℝ} :
    x ∈ frontier (tCube n) ↔ x ∈ tCube n ∧ ∃ i, x i = 0 ∨ x i = 1 := by
  rw [(isClosed_tCube n).frontier_eq, interior_tCube]
  simp only [mem_sdiff, mem_pi, mem_univ, forall_true_left, mem_Ioo, not_forall, not_and_or,
    not_lt]
  constructor
  · rintro ⟨hx, i, h | h⟩
    · exact ⟨hx, i, Or.inl (le_antisymm h (hx i (mem_univ _)).1)⟩
    · exact ⟨hx, i, Or.inr (le_antisymm (hx i (mem_univ _)).2 h)⟩
  · rintro ⟨hx, i, h | h⟩
    · exact ⟨hx, i, Or.inl h.le⟩
    · exact ⟨hx, i, Or.inr h.ge⟩

/-- The barycentric chart `Δⁿ ≃ₜ sSimp`, dropping the zeroth coordinate. -/
noncomputable def chart : stdSimplex ℝ (Fin (n + 1)) ≃ₜ sSimp n where
  toFun x := ⟨fun i => x.1 i.succ, fun i => x.2.1 _, by
    have h : x.1 0 + ∑ i : Fin n, x.1 i.succ = 1 := by rw [← Fin.sum_univ_succ]; exact x.2.2
    have h0 : 0 ≤ x.1 0 := x.2.1 0
    show ∑ i : Fin n, x.1 i.succ ≤ 1
    linarith⟩
  invFun y := ⟨Fin.cons (1 - ∑ i, y.1 i) y.1, fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]; linarith [y.2.2]
      · simp only [Fin.cons_succ]; exact y.2.1 i, by
      rw [Fin.sum_univ_succ]; simp⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · have h : x.1 0 + ∑ i : Fin n, x.1 i.succ = 1 := by rw [← Fin.sum_univ_succ]; exact x.2.2
      show 1 - ∑ i : Fin n, x.1 i.succ = x.1 0
      linarith
    · rfl
  right_inv y := by
    apply Subtype.ext
    funext i
    rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      fun_prop
    · simp only [Fin.cons_succ]
      exact (continuous_apply i).comp continuous_subtype_val

lemma chart_mem_frontier (x : stdSimplex ℝ (Fin (n + 1))) :
    ((chart n x : sSimp n) : Fin n → ℝ) ∈ frontier (sSimp n) ↔ ∃ j, x.1 j = 0 := by
  rw [mem_frontier_sSimp]
  have h : x.1 0 + ∑ i : Fin n, x.1 i.succ = 1 := by rw [← Fin.sum_univ_succ]; exact x.2.2
  change (_ ∧ ((∃ i : Fin n, x.1 i.succ = 0) ∨ ∑ i : Fin n, x.1 i.succ = 1)) ↔ _
  constructor
  · rintro ⟨-, ⟨i, hi⟩ | h'⟩
    · exact ⟨_, hi⟩
    · exact ⟨0, by linarith⟩
  · rintro ⟨j, hj⟩
    refine ⟨(chart n x).2, ?_⟩
    revert hj
    refine Fin.cases (motive := fun j => x.1 j = 0 → _) (fun h0 => Or.inr (by linarith))
      (fun i hi => Or.inl ⟨i, hi⟩) j

/-- The cube in `ℝⁿ` as `I^(Fin n)`. -/
noncomputable def cubeHomeo : tCube n ≃ₜ (Fin n → unitInterval) where
  toFun y i := ⟨(y : Fin n → ℝ) i, y.2 i (mem_univ _)⟩
  invFun z := ⟨fun i => (z i : ℝ), fun i _ => (z i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i)).subtype_mk _

lemma cubeHomeo_mem_boundary (y : tCube n) :
    cubeHomeo n y ∈ Cube.boundary (Fin n) ↔ (y : Fin n → ℝ) ∈ frontier (tCube n) := by
  rw [mem_frontier_tCube]
  simp only [Cube.boundary, mem_ofPred_eq]
  constructor
  · rintro ⟨i, h | h⟩
    · exact ⟨y.2, i, Or.inl (congrArg Subtype.val h)⟩
    · exact ⟨y.2, i, Or.inr (congrArg Subtype.val h)⟩
  · rintro ⟨-, i, h | h⟩
    · exact ⟨i, Or.inl (Subtype.ext h)⟩
    · exact ⟨i, Or.inr (Subtype.ext h)⟩

/-- **The simplex and the cube are homeomorphic as pairs.** -/
theorem exists_simplexCubeHomeo :
    ∃ h : stdSimplex ℝ (Fin (n + 1)) ≃ₜ (Fin n → unitInterval),
      ∀ x, h x ∈ Cube.boundary (Fin n) ↔ ∃ j, x.1 j = 0 := by
  obtain ⟨e, h1, h2⟩ := exists_homeomorph n
  let E : sSimp n ≃ₜ tCube n := (e.image (sSimp n)).trans (Homeomorph.setCongr h1)
  refine ⟨(chart n).trans (E.trans (cubeHomeo n)), fun x => ?_⟩
  change cubeHomeo n (E (chart n x)) ∈ _ ↔ _
  rw [cubeHomeo_mem_boundary, ← chart_mem_frontier]
  change e ((chart n x : sSimp n) : Fin n → ℝ) ∈ frontier (tCube n) ↔ _
  rw [← h2]
  exact ⟨fun ⟨y, hy, hxy⟩ => e.injective hxy ▸ hy, fun h => ⟨_, h, rfl⟩⟩

end SimplexCube

end StableAdams.GammaSpaceHomotopyTheory
