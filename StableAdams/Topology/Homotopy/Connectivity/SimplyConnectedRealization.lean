module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.Basic
import all TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.HomotopyGroup.InducedMap
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Points
import Std.Internal.Order.Automation
import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
import TauCeti.Topology.CWComplex.Classical.Skeleton.Homotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simple connectivity of realizations with one vertex and filled edges

Let `K` be a simplicial set with exactly one vertex `v₀`, in which every edge `e` is the face
`d₁ σ` of a `2`-simplex `σ` whose two other faces `d₀ σ`, `d₂ σ` are degenerate. Then
`π₁(|K|) = 0` (**`subsingleton_pi1_of_filled`**).

Proof: in the classical CW structure of `|K|` (cells = nondegenerate simplices), the closed
`1`-cell of `e` is homotopic relative to its boundary to the constant map, through the straight-line
deformation `(w₀, 0, w₁) ↦ (w₀ - t m, 2 t m, w₁ - t m)` (`m = min w₀ w₁`) of `Δ²` read through `σ`.
These cell homotopies extend to a homotopy of the identity relative to the vertex, ending at a map
`g` that collapses the `1`-skeleton (`exists_homotopicRel_cellMap`). Every loop is homotopic into the
`1`-skeleton (`surjective_homotopyGroupMap_skeletonLT`), hence trivial.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Metric Set Topology Topology.RelCWComplex unitInterval
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RealizationCW

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaConnectivity

/-! ### Geometry of `Δ²` -/

instance subsingleton_stdSimplex_one : Subsingleton (stdSimplex ℝ (Fin 1)) := by
  refine ⟨fun a b => Subtype.ext (funext fun i => ?_)⟩
  have ha := a.2.2; have hb := b.2.2
  simp only [Finset.univ_unique, Finset.sum_singleton] at ha hb
  rw [Subsingleton.elim i default, ha, hb]

/-- The straight-line deformation of the edge `[0, 2]` of `Δ²` onto the horn `[0, 1] ∪ [1, 2]`. -/
def edgeDeform (t : I) (w : stdSimplex ℝ (Fin 2)) : stdSimplex ℝ (Fin 3) :=
  ⟨![w.1 0 - t * min (w.1 0) (w.1 1), 2 * t * min (w.1 0) (w.1 1), w.1 1 - t * min (w.1 0) (w.1 1)], by
    have h0 := w.2.1 0; have h1 := w.2.1 1
    have hs := w.2.2
    simp only [Fin.sum_univ_two] at hs
    have ht0 := t.2.1; have ht1 := t.2.2
    have hm0 : 0 ≤ min (w.1 0) (w.1 1) := le_min h0 h1
    have hma : min (w.1 0) (w.1 1) ≤ w.1 0 := min_le_left _ _
    have hmb : min (w.1 0) (w.1 1) ≤ w.1 1 := min_le_right _ _
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp
      · nlinarith [mul_le_mul_of_nonneg_right ht1 hm0]
      · positivity
      · nlinarith [mul_le_mul_of_nonneg_right ht1 hm0]
    · rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      linarith⟩

theorem continuous_edgeDeform : Continuous fun p : I × stdSimplex ℝ (Fin 2) => edgeDeform p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have hw : ∀ i, Continuous fun p : I × stdSimplex ℝ (Fin 2) => p.2.1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous fun p : I × stdSimplex ℝ (Fin 2) => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hm := (hw 0).min (hw 1)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (hw 0).sub (ht.mul hm)
  · exact (continuous_const.mul ht).mul hm
  · exact (hw 1).sub (ht.mul hm)

theorem edgeDeform_coe (t : I) (w : stdSimplex ℝ (Fin 2)) (i : Fin 3) :
    (edgeDeform t w).1 i =
      ![w.1 0 - t * min (w.1 0) (w.1 1), 2 * t * min (w.1 0) (w.1 1), w.1 1 - t * min (w.1 0) (w.1 1)] i := rfl

theorem map_delta_apply {n : ℕ} (i : Fin (n + 2)) (u : stdSimplex ℝ (Fin (n + 1))) (j : Fin (n + 2)) :
    (stdSimplex.map (SimplexCategory.δ i).toOrderHom u).1 j =
      ∑ x ∈ Finset.univ.filter (fun x => i.succAbove x = j), u.1 x := by
  change FunOnFinite.linearMap ℝ ℝ _ u.1 j = _
  rw [FunOnFinite.linearMap_apply_apply]
  rfl

theorem edgeDeform_zero (w : stdSimplex ℝ (Fin 2)) :
    edgeDeform 0 w = stdSimplex.map (SimplexCategory.δ (1 : Fin 3)).toOrderHom w := by
  refine Subtype.ext (funext fun j => ?_)
  rw [map_delta_apply]
  change ![w.1 0 - (0 : ℝ) * _, 2 * (0 : ℝ) * _, w.1 1 - (0 : ℝ) * _] j = _
  fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_two, Fin.succAbove]

/-- The point of `Δ¹` with coordinates `(a, b)`. -/
def pt2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : stdSimplex ℝ (Fin 2) :=
  ⟨![a, b], fun i => by fin_cases i <;> simpa, by
    rw [Fin.sum_univ_two]; simpa using hab⟩

theorem eq_map_delta_two (p : stdSimplex ℝ (Fin 3)) (hp : p.1 2 = 0) :
    ∃ u : stdSimplex ℝ (Fin 2), p = stdSimplex.map (SimplexCategory.δ (2 : Fin 3)).toOrderHom u := by
  have hs : p.1 0 + p.1 1 + p.1 2 = 1 := by have := p.2.2; rwa [Fin.sum_univ_three] at this
  refine ⟨pt2 (p.1 0) (p.1 1) (p.2.1 0) (p.2.1 1) (by linarith), ?_⟩
  refine Subtype.ext (funext fun j => ?_)
  rw [map_delta_apply]
  fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_two, Fin.succAbove, pt2, hp]

theorem eq_map_delta_zero (p : stdSimplex ℝ (Fin 3)) (hp : p.1 0 = 0) :
    ∃ u : stdSimplex ℝ (Fin 2), p = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)).toOrderHom u := by
  have hs : p.1 0 + p.1 1 + p.1 2 = 1 := by have := p.2.2; rwa [Fin.sum_univ_three] at this
  refine ⟨pt2 (p.1 1) (p.1 2) (p.2.1 1) (p.2.1 2) (by linarith), ?_⟩
  refine Subtype.ext (funext fun j => ?_)
  rw [map_delta_apply]
  fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_two, Fin.succAbove, pt2, hp]

/-! ### The edge-filling hypothesis and the cell homotopies -/

/-- Every edge `e` is `d₁ σ` for a `2`-simplex `σ` whose faces `d₀ σ` and `d₂ σ` are degenerate. -/
abbrev EdgesFilled (K : SSet.{u}) : Prop :=
  ∀ e : K _⦋1⦌, ∃ s : K _⦋2⦌, K.map (SimplexCategory.δ (1 : Fin 3)).op s = e ∧
    (∃ a : K _⦋0⦌, K.map (SimplexCategory.δ (0 : Fin 3)).op s = K.map (SimplexCategory.σ (0 : Fin 1)).op a) ∧
    (∃ b : K _⦋0⦌, K.map (SimplexCategory.δ (2 : Fin 3)).op s = K.map (SimplexCategory.σ (0 : Fin 1)).op b)

section Filled

variable {K : SSet.{u}} [Subsingleton (K _⦋0⦌)] (v₀ : K _⦋0⦌) (t₀ : stdSimplex ℝ (Fin 1))

theorem simplex_zero_eq (a : K _⦋0⦌) (t : stdSimplex ℝ (Fin 1)) : simplex a t = simplex v₀ t₀ := by
  rw [Subsingleton.elim a v₀, Subsingleton.elim t t₀]

theorem simplex_degen {n : ℕ} (c : ⦋n⦌ ⟶ ⦋0⦌) (a : K _⦋0⦌) (w : stdSimplex ℝ (Fin (n + 1))) :
    simplex (K.map c.op a) w = simplex v₀ t₀ := by
  rw [simplex_map]
  exact simplex_zero_eq v₀ t₀ _ _

/-- The base point, as a point of the CW complex `univ`. -/
def basePt : (Set.univ : Set (SSet.toTop.obj K)) := ⟨simplex v₀ t₀, trivial⟩

theorem min_eq_zero_of_sphere (y : closedBall (0 : Fin 1 → ℝ) 1) (hy : (y : Fin 1 → ℝ) ∈ sphere 0 1) :
    min ((ballSimplex 1 y).1 0) ((ballSimplex 1 y).1 1) = 0 := by
  have hn : ¬ ∀ j, 0 < (ballSimplex 1 y).1 j := by
    rw [ballSimplex_pos_iff]
    intro hb
    rw [mem_ball_zero_iff] at hb
    rw [mem_sphere_zero_iff_norm] at hy
    linarith
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  have h0 := (ballSimplex 1 y).2.1 0
  have h1 := (ballSimplex 1 y).2.1 1
  fin_cases j
  · have : (ballSimplex 1 y).1 0 = 0 := le_antisymm hj h0
    simp [this, h1]
  · have : (ballSimplex 1 y).1 1 = 0 := le_antisymm hj h1
    simp [this, h0]

theorem edgeDeform_of_min_zero (t : I) (w : stdSimplex ℝ (Fin 2)) (hw : min (w.1 0) (w.1 1) = 0) :
    edgeDeform t w = edgeDeform 0 w := by
  refine Subtype.ext (funext fun j => ?_)
  rw [edgeDeform_coe, edgeDeform_coe, hw]; simp

theorem simplex_edgeDeform_one {s : K _⦋2⦌}
    (ha : ∃ a : K _⦋0⦌, K.map (SimplexCategory.δ (0 : Fin 3)).op s = K.map (SimplexCategory.σ (0 : Fin 1)).op a)
    (hb : ∃ b : K _⦋0⦌, K.map (SimplexCategory.δ (2 : Fin 3)).op s = K.map (SimplexCategory.σ (0 : Fin 1)).op b)
    (w : stdSimplex ℝ (Fin 2)) : simplex s (edgeDeform 1 w) = simplex v₀ t₀ := by
  rcases le_total (w.1 0) (w.1 1) with h | h
  · obtain ⟨u, hu⟩ := eq_map_delta_zero (edgeDeform 1 w) (by
      rw [edgeDeform_coe, min_eq_left h]; simp)
    obtain ⟨a, ha⟩ := ha
    rw [hu, ← simplex_map, ha]
    exact simplex_degen v₀ t₀ _ a u
  · obtain ⟨u, hu⟩ := eq_map_delta_two (edgeDeform 1 w) (by
      rw [edgeDeform_coe, min_eq_right h]; simp)
    obtain ⟨b, hb⟩ := hb
    rw [hu, ← simplex_map, hb]
    exact simplex_degen v₀ t₀ _ b u

variable (hK : EdgesFilled K)

/-- The homotopy of the closed `1`-cell of an edge to the constant map, relative to its boundary. -/
def cellHomotopy (j : K.nonDegenerate 1) :
    ((ContinuousMap.id (Set.univ : Set (SSet.toTop.obj K))).comp (TauCeti.cellMap (C := (Set.univ : Set (SSet.toTop.obj K))) (n := 1) j)).HomotopyRel
      (ContinuousMap.const _ (basePt v₀ t₀)) {y | (y : Fin 1 → ℝ) ∈ sphere 0 1} where
  toFun p := ⟨simplex (hK j.1).choose (edgeDeform p.1 (ballSimplex 1 p.2)), trivial⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((simplex _).continuous.comp ?_) _
    exact continuous_edgeDeform.comp (continuous_fst.prodMk ((ballSimplex 1).continuous.comp continuous_snd))
  map_zero_left y := by
    refine Subtype.ext ?_
    change simplex _ (edgeDeform 0 (ballSimplex 1 y)) = chi j.1 y
    rw [edgeDeform_zero, ← simplex_map, (hK j.1).choose_spec.1, chi_of_mem j.1 y.2]
  map_one_left y := by
    refine Subtype.ext ?_
    exact simplex_edgeDeform_one v₀ t₀ (hK j.1).choose_spec.2.1 (hK j.1).choose_spec.2.2 _
  prop' t y hy := by
    refine Subtype.ext ?_
    change simplex _ (edgeDeform t (ballSimplex 1 y)) = chi j.1 y
    rw [edgeDeform_of_min_zero t _ (min_eq_zero_of_sphere y hy), edgeDeform_zero, ← simplex_map,
      (hK j.1).choose_spec.1, chi_of_mem j.1 y.2]

end Filled

/-! ### Collapsing the `1`-skeleton -/

section Main

variable {K : SSet.{u}} [Subsingleton (K _⦋0⦌)] (v₀ : K _⦋0⦌) (t₀ : stdSimplex ℝ (Fin 1))

theorem eq_of_mem_skeletonLT_one {x : SSet.toTop.obj K}
    (hx : x ∈ (skeletonLT (Set.univ : Set (SSet.toTop.obj K)) ((0 + 1 : ℕ) : ℕ∞) : Set _)) :
    x = simplex v₀ t₀ := by
  rcases TauCeti.mem_skeletonLT_or_exists_map hx with h | ⟨j, y, -, rfl⟩
  · rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty] at h
    exact h.elim
  · show chi (j : K.nonDegenerate 0).1 y = _
    exact simplex_zero_eq v₀ t₀ _ _

theorem simplex_mem_skeletonLT_one :
    simplex v₀ t₀ ∈ (skeletonLT (Set.univ : Set (SSet.toTop.obj K)) ((0 + 1 : ℕ) : ℕ∞) : Set _) := by
  have h := TauCeti.map_mem_skeletonLT_succ (C := (Set.univ : Set (SSet.toTop.obj K)))
    (n := 0) (⟨v₀, by rw [SSet.nondegenerate_zero]; trivial⟩ : K.nonDegenerate 0) (y := 0)
    (by rw [norm_zero]; exact zero_le_one)
  have he : (RelCWComplex.map (C := (Set.univ : Set (SSet.toTop.obj K))) 0
      (⟨v₀, by rw [SSet.nondegenerate_zero]; trivial⟩ : K.nonDegenerate 0) 0 : SSet.toTop.obj K) = simplex v₀ t₀ :=
    simplex_zero_eq v₀ t₀ _ _
  rwa [he] at h

theorem map_eq_genLoopConst {N A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y] {a : A} {c : Y}
    (f : C(A, Y)) (hf : f a = c) (h : f = ContinuousMap.const A c) (β : HomotopyGroup N A a) :
    HomotopyGroup.map f hf β = ⟦(GenLoop.const : GenLoop N Y c)⟧ := by
  subst h
  exact HomotopyGroup.map_continuousMap_const_apply c hf β

/-- `π₁` of the CW complex `univ ⊆ |K|` vanishes. -/
theorem subsingleton_pi1_univ (hK : EdgesFilled K) :
    Subsingleton (HomotopyGroup (Fin 1) (Set.univ : Set (SSet.toTop.obj K)) (basePt v₀ t₀)) := by
  obtain ⟨g, ⟨H⟩, hg⟩ := TauCeti.exists_homotopicRel_cellMap
    (C := (Set.univ : Set (SSet.toTop.obj K))) 1 (ContinuousMap.id _)
    (fun _ => ContinuousMap.const _ (basePt v₀ t₀)) (fun j => ⟨cellHomotopy v₀ t₀ hK j⟩)
  let A : Set (SSet.toTop.obj K) := (skeletonLT (Set.univ : Set (SSet.toTop.obj K)) (((1 : ℕ) : ℕ∞) + 1) : Set _)
  have hgA : ∀ x : SSet.toTop.obj K, x ∈ A → g ⟨x, trivial⟩ = basePt v₀ t₀ := by
    intro x hx
    have hx' : x ∈ (skeletonLT (Set.univ : Set (SSet.toTop.obj K)) ((1 + 1 : ℕ) : ℕ∞) : Set _) := by
      rw [Nat.cast_succ]; exact hx
    rcases TauCeti.mem_skeletonLT_or_exists_map hx' with h | ⟨j, y, hy, rfl⟩
    · refine ((H.fst_eq_snd (x := ⟨x, trivial⟩) (by simpa using h)).symm).trans (Subtype.ext ?_)
      exact eq_of_mem_skeletonLT_one v₀ t₀ (by simpa using h)
    · exact hg j ⟨y, mem_closedBall_zero_iff.2 hy.le⟩
  have hAC : A ⊆ Set.univ := subset_univ _
  have ha1 := simplex_mem_skeletonLT_one v₀ t₀
  let a : A := ⟨simplex v₀ t₀, RelCWComplex.skeletonLT_mono (by norm_num) ha1⟩
  have hsurj := TauCeti.surjective_homotopyGroupMap_skeletonLT
    (C := (Set.univ : Set (SSet.toTop.obj K))) (N := Fin 1) (n := 1) (by simp) rfl hAC a
  let i := ContinuousMap.inclusion hAC
  let S : Set A := i ⁻¹' {x | (x : SSet.toTop.obj K) ∈ skeletonLT (Set.univ : Set (SSet.toTop.obj K)) ((1 : ℕ) : ℕ∞)}
  have haS : a ∈ S := ha1
  have Hi : i.HomotopicRel (g.comp i) S :=
    ⟨{ toHomotopy := (H.toHomotopy.compContinuousMap i).cast (ContinuousMap.id_comp i) rfl
       prop' := fun t x hx => H.prop t (i x) hx }⟩
  have key : ∀ α : HomotopyGroup (Fin 1) (Set.univ : Set (SSet.toTop.obj K)) (basePt v₀ t₀),
      α = ⟦(GenLoop.const : GenLoop (Fin 1) _ (basePt v₀ t₀))⟧ := by
    intro α
    obtain ⟨β, rfl⟩ := hsurj α
    rw [HomotopyGroup.map_eq_of_homotopicRel rfl haS Hi]
    exact map_eq_genLoopConst _ _ (ContinuousMap.ext fun x => hgA x.1 x.2) β
  exact ⟨fun α β => (key α).trans (key β).symm⟩

/-- **`π₁(|K|) = 0`** for a simplicial set with one vertex in which every edge is filled. -/
theorem subsingleton_pi1_of_filled (hK : EdgesFilled K) :
    Subsingleton (HomotopyGroup (Fin 1) (SSet.toTop.obj K) (simplex v₀ t₀)) := by
  have := subsingleton_pi1_univ v₀ t₀ hK
  exact (StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.homotopyGroupMulEquiv (N := Fin 1)
    (Homeomorph.Set.univ (SSet.toTop.obj K)) (x := basePt v₀ t₀) rfl).symm.injective.subsingleton

end Main

end StableAdams.ConnectiveComplexKTheory.GammaConnectivity
