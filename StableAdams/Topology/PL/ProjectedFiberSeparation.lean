module

public import StableAdams.Topology.PL.FiniteAffineChart
public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-!
# Projected fibre separation for finite affine chart data

Let `f : I^{m+1} → Z` (Hausdorff `Z`) have finite affine chart data (`PointedSimplicialSetModel.FiniteAffineChartData`)
for finitely many cells `e_α` of dimension `r+1` and one further cell `e` of dimension `s+1`.

* `exists_separated_points`: if `m + 1 ≤ r + s`, there are points `p_α ∈ U_α ⊆ e_α` and
  `q ∈ U ⊆ e` (in the open sets of the data, hence interior points of the cells) whose inverse
  images have disjoint projections to `I^m` along the last coordinate.
* `exists_separating_graph`: if moreover the last-top face and the coordinate sides of `f` avoid
  `q` and the last-bottom face avoids every `p_α`, there is a continuous `φ : I^m → [0,1)`, zero
  on the coordinate boundary, with every point of `f⁻¹(q)` strictly below its graph and every point
  of each `f⁻¹(p_α)` strictly above it.

General position is obtained from Haar measure: a proper affine subspace is null and a nonempty
open set is not (`exists_mem_avoid`); the dimension bounds are rank–nullity for the affine pieces.
-/

open Set MeasureTheory Module Topology
open scoped unitInterval

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.AffineSep

open StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel

/-! ### General position -/

lemma mk'_ne_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : E) (W : Submodule ℝ E) (h : finrank ℝ W < finrank ℝ E) : AffineSubspace.mk' p W ≠ ⊤ := by
  intro htop
  have := congrArg AffineSubspace.direction htop
  rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at this
  rw [this, finrank_top] at h
  exact lt_irrefl _ h

/-- A nonempty open subset of a Euclidean space is not covered by finitely many proper affine
subspaces. -/
lemma exists_mem_avoid {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    (hne : U.Nonempty) {ι : Type*} [Finite ι] (S : ι → AffineSubspace ℝ (EuclideanSpace ℝ (Fin k)))
    (hS : ∀ i, S i ≠ ⊤) : ∃ p ∈ U, ∀ i, p ∉ S i := by
  by_contra h
  push Not at h
  have : Countable ι := Finite.to_countable
  have hsub : U ⊆ ⋃ i, (S i : Set (EuclideanSpace ℝ (Fin k))) := fun p hp =>
    mem_iUnion.2 (h p hp)
  have h0 : volume (⋃ i, (S i : Set (EuclideanSpace ℝ (Fin k)))) = 0 :=
    measure_iUnion_null fun i => Measure.addHaar_affineSubspace _ _ (hS i)
  exact (hU.measure_ne_zero volume hne) (measure_mono_null hsub h0)

/-! ### The setting -/

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] {m r s : ℕ} {f : C(Fin (m + 1) → I, Z)}
  {A : Type} [Fintype A] {χα : A → CellChart Z (r + 1)}
  (Dα : ∀ α, FiniteAffineChartData f (χα α)) {χ : CellChart Z (s + 1)}
  (D : FiniteAffineChartData f χ)

/-- The affine formula of a piece. -/
def pieceMap {a : ℕ} {χ' : CellChart Z a} (D' : FiniteAffineChartData f χ') (i : D'.ι) :
    (Fin (m + 1) → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin a) :=
  Classical.choose (D'.affine i)

lemma pieceMap_spec {a : ℕ} {χ' : CellChart Z a} (D' : FiniteAffineChartData f χ') (i : D'.ι)
    (x : Fin (m + 1) → I) (hx : x ∈ (D'.piece i).carrier) :
    χ'.φ ⟨f x, D'.mapsTo x (D'.K_eq ▸ mem_iUnion.2 ⟨i, hx⟩)⟩ = pieceMap D' i (cubeToReal x) :=
  Classical.choose_spec (D'.affine i) x hx

/-- A point of `U` has its inverse image in the pieces, with the affine formula. -/
lemma exists_piece {a : ℕ} {χ' : CellChart Z a} (D' : FiniteAffineChartData f χ') {u : χ'.e}
    (hu : u ∈ D'.U) {x : Fin (m + 1) → I} (hx : f x = u) :
    ∃ i, pieceMap D' i (cubeToReal x) = χ'.φ u := by
  have hxe : f x ∈ χ'.e := hx ▸ u.2
  have hsub : (⟨f x, hxe⟩ : χ'.e) = u := Subtype.ext hx
  have hK := D'.preimage_U x hxe (hsub ▸ hu)
  rw [D'.K_eq, mem_iUnion] at hK
  obtain ⟨i, hi⟩ := hK
  refine ⟨i, ?_⟩
  rw [← pieceMap_spec D' i x hi]
  exact congrArg χ'.φ (Subtype.ext hx)

lemma isOpen_image_U {a : ℕ} {χ' : CellChart Z a} (D' : FiniteAffineChartData f χ') :
    IsOpen (χ'.φ '' D'.U) :=
  χ'.φ.isOpenMap _ D'.isOpen_U

/-- The vertical line direction. -/
def vertical (m : ℕ) : Submodule ℝ (Fin (m + 1) → ℝ) :=
  Submodule.span ℝ {Pi.single (Fin.last m) 1}

lemma sub_mem_vertical {x x' : Fin (m + 1) → I} (h : Fin.init x = Fin.init x') :
    cubeToReal x - cubeToReal x' ∈ vertical m := by
  rw [vertical, Submodule.mem_span_singleton]
  refine ⟨(x (Fin.last m) : ℝ) - x' (Fin.last m), funext fun i => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [cubeToReal]
  · have := congrFun h j
    simp only [Fin.init] at this
    simp [cubeToReal, this, (Fin.castSucc_lt_last j).ne]

/-! ### The points -/

omit [Fintype A] in
/-- **Choice of separated points.** -/
theorem exists_separated_points (hdim : m + 1 ≤ r + s) :
    ∃ (p : ∀ α, (χα α).e) (q : χ.e), (∀ α, p α ∈ (Dα α).U) ∧ q ∈ D.U ∧
      ∀ α, Disjoint (Fin.init '' (f ⁻¹' {((p α : (χα α).e) : Z)}))
        (Fin.init '' (f ⁻¹' {(q : Z)})) := by
  classical
  have := D.fintype
  have := fun α => (Dα α).fintype
  -- non-surjective pieces of the second chart
  let L : D.ι → (Fin (m + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (s + 1)) := fun i =>
    (pieceMap D i).linear
  let Sq : {i : D.ι // ¬ Function.Surjective (L i)} →
      AffineSubspace ℝ (EuclideanSpace ℝ (Fin (s + 1))) := fun i =>
    AffineSubspace.mk' (pieceMap D i.1 0) (LinearMap.range (L i.1))
  have hSq : ∀ i, Sq i ≠ ⊤ := by
    intro i
    refine mk'_ne_top _ _ (lt_of_le_of_ne (Submodule.finrank_le _) fun h => i.2 ?_)
    exact LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq h)
  obtain ⟨q', hq'U, hq'⟩ := exists_mem_avoid (isOpen_image_U D)
    (D.nonempty_U.image _) Sq hSq
  obtain ⟨q, hqU, hqq'⟩ := hq'U
  -- surjective pieces with a point over `q`
  let J := {i : D.ι // Function.Surjective (L i) ∧ ∃ x, pieceMap D i x = q'}
  let xJ : J → (Fin (m + 1) → ℝ) := fun i => Classical.choose i.2.2
  have hxJ : ∀ i, pieceMap D i.1 (xJ i) = q' := fun i => Classical.choose_spec i.2.2
  let V : J → Submodule ℝ (Fin (m + 1) → ℝ) := fun i => LinearMap.ker (L i.1) ⊔ vertical m
  have hV : ∀ i, finrank ℝ (V i) ≤ r := by
    intro i
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.ker (L i.1)) (vertical m)
    have h2 : finrank ℝ (vertical m) ≤ 1 :=
      (finrank_span_singleton (K := ℝ)
        (by simp : (Pi.single (Fin.last m) (1 : ℝ) : Fin (m + 1) → ℝ) ≠ 0)).le
    have h3 := LinearMap.finrank_range_add_finrank_ker (L i.1)
    rw [LinearMap.range_eq_top.2 i.2.1, finrank_top, finrank_euclideanSpace_fin,
      Module.finrank_fin_fun] at h3
    have h4 : finrank ℝ (V i) ≤ finrank ℝ (LinearMap.ker (L i.1)) + finrank ℝ (vertical m) := h1
    omega
  -- the first charts
  have hp : ∀ α, ∃ p' ∈ (χα α).φ '' (Dα α).U, ∀ ij : J × (Dα α).ι,
      p' ∉ AffineSubspace.mk' (pieceMap (Dα α) ij.2 (xJ ij.1))
        ((V ij.1).map (pieceMap (Dα α) ij.2).linear) := by
    intro α
    have : Finite J := Subtype.finite
    refine exists_mem_avoid (isOpen_image_U (Dα α)) ((Dα α).nonempty_U.image _) _
      fun ij => mk'_ne_top _ _ ?_
    rw [finrank_euclideanSpace_fin]
    exact lt_of_le_of_lt ((Submodule.finrank_map_le _ _).trans (hV ij.1)) (Nat.lt_succ_self r)
  choose p' hp'U hp' using hp
  have hpU : ∀ α, ∃ p ∈ (Dα α).U, (χα α).φ p = p' α := fun α => hp'U α
  choose p hpU hpp' using hpU
  refine ⟨p, q, hpU, hqU, fun α => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
  -- `x'` lies over `q` in a surjective piece
  obtain ⟨i, hi⟩ := exists_piece D hqU hx'
  rw [hqq'] at hi
  have hsurj : Function.Surjective (L i) := by
    by_contra hns
    apply hq' ⟨i, hns⟩
    rw [AffineSubspace.mem_mk']
    refine ⟨cubeToReal x' -ᵥ 0, ?_⟩
    change (pieceMap D i).linear (cubeToReal x' -ᵥ 0) = q' -ᵥ pieceMap D i 0
    rw [AffineMap.linearMap_vsub, hi]
  let iJ : J := ⟨i, hsurj, ⟨_, hi⟩⟩
  -- `x` lies over `p α` in a piece
  obtain ⟨j, hj⟩ := exists_piece (Dα α) (hpU α) hx
  rw [hpp'] at hj
  apply hp' α (iJ, j)
  rw [AffineSubspace.mem_mk']
  refine ⟨cubeToReal x -ᵥ xJ iJ, ?_, ?_⟩
  · change cubeToReal x - xJ iJ ∈ LinearMap.ker (L i) ⊔ vertical m
    have hk : cubeToReal x' - xJ iJ ∈ LinearMap.ker (L i) := by
      rw [LinearMap.mem_ker]
      change (pieceMap D i).linear (cubeToReal x' -ᵥ xJ iJ) = 0
      rw [AffineMap.linearMap_vsub, hi, hxJ iJ, vsub_self]
    have hv := sub_mem_vertical hxx'.symm
    have : cubeToReal x - xJ iJ = (cubeToReal x' - xJ iJ) + (cubeToReal x - cubeToReal x') := by
      abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hk) (Submodule.mem_sup_right hv)
  · change (pieceMap (Dα α) j).linear (cubeToReal x -ᵥ xJ iJ) = _
    rw [AffineMap.linearMap_vsub, hj]

/-! ### The separating graph -/

lemma continuous_init : Continuous (Fin.init : (Fin (m + 1) → I) → (Fin m → I)) :=
  continuous_pi fun _ => continuous_apply _

lemma isClosed_cubeBoundary : IsClosed (Cube.boundary (Fin m)) := by
  have : Cube.boundary (Fin m) = ⋃ i : Fin m, ({y : Fin m → I | y i = 0} ∪ {y | y i = 1}) := by
    ext y; simp [Cube.boundary]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

omit [T2Space Z] in
lemma isCompact_preimage_point [T2Space Z] (z : Z) : IsCompact (f ⁻¹' {z}) :=
  (isClosed_singleton.preimage f.continuous).isCompact

/-- **The separating graph.** -/
theorem exists_separating_graph (p : ∀ α, (χα α).e) (q : χ.e)
    (hdisj : ∀ α, Disjoint (Fin.init '' (f ⁻¹' {((p α : (χα α).e) : Z)}))
      (Fin.init '' (f ⁻¹' {(q : Z)})))
    (htop : ∀ x : Fin (m + 1) → I, x (Fin.last m) = 1 → f x ≠ q)
    (hside : ∀ x : Fin (m + 1) → I, Fin.init x ∈ Cube.boundary (Fin m) → f x ≠ q)
    (hbot : ∀ α (x : Fin (m + 1) → I), x (Fin.last m) = 0 → f x ≠ p α) :
    ∃ φ : C(Fin m → I, ℝ), (∀ y, 0 ≤ φ y ∧ φ y < 1) ∧ (∀ y ∈ Cube.boundary (Fin m), φ y = 0) ∧
      (∀ x, f x = q → (x (Fin.last m) : ℝ) < φ (Fin.init x)) ∧
      (∀ α x, f x = p α → φ (Fin.init x) < x (Fin.last m)) := by
  have hpos : ∀ α x, f x = p α → (0 : ℝ) < x (Fin.last m) := by
    intro α x hx
    refine lt_of_le_of_ne (x (Fin.last m)).2.1 fun h => hbot α x ?_ hx
    exact Subtype.ext h.symm
  by_cases hQ : (f ⁻¹' {(q : Z)}).Nonempty
  · obtain ⟨x0, hx0, hmax⟩ := (isCompact_preimage_point (f := f) (q : Z)).exists_isMaxOn hQ
      ((continuous_subtype_val.comp (continuous_apply (Fin.last m))).continuousOn)
    set c : ℝ := (x0 (Fin.last m) : ℝ)
    have hc1 : c < 1 := lt_of_le_of_ne (x0 (Fin.last m)).2.2 fun h => htop x0 (Subtype.ext h) hx0
    set c' : ℝ := (c + 1) / 2
    have hc' : c < c' := by simp only [c']; linarith
    have hc'1 : c' < 1 := by simp only [c']; linarith
    have hc'0 : 0 ≤ c' := by simp only [c']; linarith [(x0 (Fin.last m)).2.1]
    let Q := Fin.init '' (f ⁻¹' {(q : Z)})
    let P := ⋃ α, Fin.init '' (f ⁻¹' {((p α : (χα α).e) : Z)})
    have hQc : IsClosed Q :=
      ((isCompact_preimage_point (f := f) _).image continuous_init).isClosed
    have hPc : IsClosed P := isClosed_iUnion_of_finite fun α =>
      ((isCompact_preimage_point (f := f) _).image continuous_init).isClosed
    have hd : Disjoint (P ∪ Cube.boundary (Fin m)) Q := by
      refine Set.disjoint_union_left.2 ⟨Set.disjoint_iUnion_left.2 fun α => hdisj α, ?_⟩
      rw [Set.disjoint_left]
      rintro y hy ⟨x, hx, rfl⟩
      exact hside x hy hx
    obtain ⟨g, hg0, hg1, hg01⟩ := exists_continuous_zero_one_of_isClosed
      (hPc.union isClosed_cubeBoundary) hQc hd
    refine ⟨ContinuousMap.const _ c' * g, fun y => ?_, fun y hy => ?_, fun x hx => ?_,
      fun α x hx => ?_⟩
    · simp only [ContinuousMap.mul_apply, ContinuousMap.const_apply]
      obtain ⟨h0, h1⟩ := hg01 y
      exact ⟨mul_nonneg hc'0 h0, lt_of_le_of_lt (mul_le_of_le_one_right hc'0 h1) hc'1⟩
    · simp only [ContinuousMap.mul_apply, ContinuousMap.const_apply]
      rw [hg0 (Or.inr hy)]; simp
    · simp only [ContinuousMap.mul_apply, ContinuousMap.const_apply]
      rw [hg1 ⟨x, hx, rfl⟩, Pi.one_apply, mul_one]
      exact lt_of_le_of_lt (hmax hx) hc'
    · simp only [ContinuousMap.mul_apply, ContinuousMap.const_apply]
      rw [hg0 (Or.inl (mem_iUnion.2 ⟨α, x, hx, rfl⟩)), Pi.zero_apply, mul_zero]
      exact hpos α x hx
  · refine ⟨0, fun y => ⟨le_rfl, by simp⟩, fun y _ => rfl, fun x hx => ?_,
      fun α x hx => hpos α x hx⟩
    exact absurd ⟨x, hx⟩ hQ

end StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.AffineSep
