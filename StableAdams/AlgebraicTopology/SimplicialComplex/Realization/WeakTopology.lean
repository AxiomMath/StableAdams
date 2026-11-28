module

public import StableAdams.Topology.CWComplex.Classical.ZeroCellRefinement
public import StableAdams.AlgebraicTopology.SimplicialComplex.Realization.OrderComplex
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The weak realization of a pre-abstract simplicial complex

For a pre-abstract simplicial complex `K` on an arbitrary vertex type `J`, `P(K)` is the set of
finitely supported nonnegative `x : J →₀ ℝ` with `Σ x = 1` and support a face of `K`.

* `Pw K`: `P(K)` with the final topology of the closed face simplices `face K F hF : Δ^F → P(K)`
  (`continuous_of_face`, `isClosed_iff`); it is Hausdorff.
* `cwComplex K : CWComplex (univ : Set (Pw K))`: the `n`-cells are the faces with `n + 1` vertices
  (`Cell`); the characteristic map of a face is `chi`, built from a homeomorphism
  of the sup-norm closed ball onto the standard simplex (`sig`, from
  `exists_homeomorph_image_interior_closure_frontier_eq_unitBall` applied to the corner simplex);
  open cell = points with support exactly `F`, closed cell = points with support in `F`.
* `incl hLK : Pw L → Pw K` for `L.faces ⊆ K.faces` is a closed embedding onto the points with
  support in `L` (`isClosedEmbedding_incl`), and that image is the CW subcomplex `subcomplex hLK`.
* `Pm K`: the same set as a metric subspace of the finite-support `ℓ¹` space `L1 J`; the identity
  `toPm K : Pw K ≃ Pm K` is continuous (`continuous_toPm`).
* the empty complex realizes to the empty space (`isEmpty_of_faces_eq_empty`).
-/

open Set Topology Function Metric

open scoped Classical

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Realization

/-! ### The closed ball as a simplex -/

section Ball

variable (n : ℕ)

/-- The corner simplex `{z ≥ 0, Σ z ≤ 1}` in `ℝ^n`. -/
def corner : Set (Fin n → ℝ) := {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ 1}

/-- Its interior `{z > 0, Σ z < 1}`. -/
def cornerInt : Set (Fin n → ℝ) := {z | (∀ i, 0 < z i) ∧ ∑ i, z i < 1}

variable {n}

theorem convex_corner : Convex ℝ (corner n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · have := hx.1 i; have := hy.1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

theorem isClosed_corner : IsClosed (corner n) := by
  have : corner n = (⋂ i, {z : Fin n → ℝ | 0 ≤ z i}) ∩ {z | ∑ i, z i ≤ 1} := by
    ext z; simp [corner]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem isOpen_cornerInt : IsOpen (cornerInt n) := by
  have : cornerInt n = (⋂ i, {z : Fin n → ℝ | 0 < z i}) ∩ {z | ∑ i, z i < 1} := by
    ext z; simp [cornerInt]
  rw [this]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem corner_subset_closedBall : corner n ⊆ closedBall 0 1 := by
  intro z hz
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_of_nonneg (hz.1 i)]
  exact (Finset.single_le_sum (fun j _ => hz.1 j) (Finset.mem_univ i)).trans hz.2

theorem cornerInt_subset : cornerInt n ⊆ corner n :=
  fun _ hz => ⟨fun i => (hz.1 i).le, hz.2.le⟩

theorem interior_corner : interior (corner n) = cornerInt n := by
  refine Subset.antisymm (fun z hz => ?_) (interior_maximal cornerInt_subset isOpen_cornerInt)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  refine ⟨fun i => ?_, ?_⟩
  · have hm : z - (ε / 2) • Pi.single i 1 ∈ corner n := by
      apply hball
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      calc ε / 2 * ‖(Pi.single i 1 : Fin n → ℝ)‖ ≤ ε / 2 * 1 := by
            gcongr
            rw [pi_norm_le_iff_of_nonneg zero_le_one]
            intro j
            by_cases h : j = i
            · subst h; simp
            · simp [h]
        _ < ε := by linarith
    have := hm.1 i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at this
    linarith
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    have hm : z + (ε / 2) • (fun _ => (1 : ℝ)) ∈ corner n := by
      apply hball
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      calc ε / 2 * ‖(fun _ => (1 : ℝ) : Fin n → ℝ)‖ ≤ ε / 2 * 1 := by
            gcongr
            rw [pi_norm_le_iff_of_nonneg zero_le_one]
            intro j; simp
        _ < ε := by linarith
    have := hm.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have : (0 : ℝ) < n * (ε / 2) := by
      have : (0 : ℝ) < n := by exact_mod_cast hpos
      positivity
    linarith

theorem interior_corner_nonempty : (interior (corner n)).Nonempty := by
  rw [interior_corner]
  refine ⟨fun _ => 1 / (n + 1), fun i => by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, div_lt_one (by positivity)]
  linarith

theorem exists_ballHomeo : ∃ h : (Fin n → ℝ) ≃ₜ (Fin n → ℝ),
    h '' interior (corner n) = ball 0 1 ∧ h '' closure (corner n) = closedBall 0 1 ∧
      h '' frontier (corner n) = sphere 0 1 :=
  exists_homeomorph_image_interior_closure_frontier_eq_unitBall convex_corner
    interior_corner_nonempty (isBounded_closedBall.subset corner_subset_closedBall)

variable (n) in
/-- A homeomorphism of `ℝ^n` taking the corner simplex onto the sup-norm closed unit ball, its
interior onto the open ball and its frontier onto the sphere. -/
def ballHomeo : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := exists_ballHomeo.choose

theorem ballHomeo_image_cornerInt : ballHomeo n '' cornerInt n = ball 0 1 := by
  rw [← interior_corner]; exact exists_ballHomeo.choose_spec.1

theorem ballHomeo_image_corner : ballHomeo n '' corner n = closedBall 0 1 := by
  rw [← isClosed_corner.closure_eq]; exact exists_ballHomeo.choose_spec.2.1

theorem ballHomeo_image_diff : ballHomeo n '' (corner n \ cornerInt n) = sphere 0 1 := by
  have : corner n \ cornerInt n = frontier (corner n) := by
    rw [← interior_corner, ← closure_sdiff_interior, isClosed_corner.closure_eq]
  rw [this]
  exact exists_ballHomeo.choose_spec.2.2

theorem ballHomeo_symm_mem_cornerInt {v : Fin n → ℝ} (hv : v ∈ ball (0 : Fin n → ℝ) 1) :
    (ballHomeo n).symm v ∈ cornerInt n := by
  rw [← ballHomeo_image_cornerInt] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rwa [Homeomorph.symm_apply_apply]

theorem ballHomeo_symm_mem_corner {v : Fin n → ℝ} (hv : v ∈ closedBall (0 : Fin n → ℝ) 1) :
    (ballHomeo n).symm v ∈ corner n := by
  rw [← ballHomeo_image_corner] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rwa [Homeomorph.symm_apply_apply]

theorem ballHomeo_symm_not_mem_cornerInt {v : Fin n → ℝ} (hv : v ∈ sphere (0 : Fin n → ℝ) 1) :
    (ballHomeo n).symm v ∉ cornerInt n := by
  rw [← ballHomeo_image_diff] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [Homeomorph.symm_apply_apply]
  exact hw.2

theorem ballHomeo_mem_closedBall {z : Fin n → ℝ} (hz : z ∈ corner n) :
    ballHomeo n z ∈ closedBall (0 : Fin n → ℝ) 1 := by
  rw [← ballHomeo_image_corner]
  exact ⟨z, hz, rfl⟩

/-- Clamping to the sup-norm closed unit ball. -/
def clamp (v : Fin n → ℝ) : Fin n → ℝ := fun i => max (-1) (min 1 (v i))

theorem continuous_clamp : Continuous (clamp (n := n)) :=
  continuous_pi fun i => continuous_const.max (continuous_const.min (continuous_apply i))

theorem clamp_mem (v : Fin n → ℝ) : clamp v ∈ closedBall (0 : Fin n → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  simp only [clamp]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clamp_of_mem {v : Fin n → ℝ} (hv : v ∈ closedBall (0 : Fin n → ℝ) 1) : clamp v = v := by
  funext i
  have := (pi_norm_le_iff_of_nonneg zero_le_one).1 (mem_closedBall_zero_iff.1 hv) i
  rw [Real.norm_eq_abs, abs_le] at this
  simp only [clamp]
  rw [min_eq_right this.2, max_eq_right this.1]

/-- The map `σ : ℝ^n → Δ^n`, a homeomorphism of the closed ball onto the standard simplex. -/
def sig (v : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc ((ballHomeo n).symm (clamp v)) (1 - ∑ i, (ballHomeo n).symm (clamp v) i)

theorem continuous_sig : Continuous (sig (n := n)) := by
  have hz := (ballHomeo n).symm.continuous.comp continuous_clamp
  refine continuous_pi fun k => ?_
  induction k using Fin.lastCases with
  | last =>
    simp only [sig, Fin.snoc_last]
    exact continuous_const.sub
      (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).comp hz)
  | cast j =>
    simp only [sig, Fin.snoc_castSucc]
    exact (continuous_apply j).comp hz

theorem sig_mem (v : Fin n → ℝ) : sig v ∈ stdSimplex ℝ (Fin (n + 1)) := by
  have hz := ballHomeo_symm_mem_corner (clamp_mem v)
  refine ⟨fun k => ?_, ?_⟩
  · induction k using Fin.lastCases with
    | last => simp only [sig, Fin.snoc_last]; linarith [hz.2]
    | cast j => simp only [sig, Fin.snoc_castSucc]; exact hz.1 j
  · simp [sig, Fin.sum_univ_castSucc]

theorem sig_pos {v : Fin n → ℝ} (hv : v ∈ ball (0 : Fin n → ℝ) 1) (k : Fin (n + 1)) :
    0 < sig v k := by
  have hz := ballHomeo_symm_mem_cornerInt hv
  rw [← clamp_of_mem (ball_subset_closedBall hv)] at hz
  induction k using Fin.lastCases with
  | last => simp only [sig, Fin.snoc_last]; linarith [hz.2]
  | cast j => simp only [sig, Fin.snoc_castSucc]; exact hz.1 j

theorem exists_sig_eq_zero {v : Fin n → ℝ} (hv : v ∈ sphere (0 : Fin n → ℝ) 1) :
    ∃ k, sig v k = 0 := by
  have hc := clamp_of_mem (sphere_subset_closedBall hv)
  have hz := ballHomeo_symm_not_mem_cornerInt hv
  have hz' := ballHomeo_symm_mem_corner (sphere_subset_closedBall hv)
  rw [← hc] at hz hz'
  by_contra hne
  push Not at hne
  apply hz
  refine ⟨fun i => lt_of_le_of_ne (hz'.1 i) ?_, ?_⟩
  · have := hne i.castSucc
    simp only [sig, Fin.snoc_castSucc] at this
    exact Ne.symm this
  · have := hne (Fin.last n)
    simp only [sig, Fin.snoc_last] at this
    exact lt_of_le_of_ne hz'.2 (fun h => this (by rw [h, sub_self]))

theorem sig_injOn : InjOn (sig (n := n)) (ball 0 1) := by
  intro v hv w hw h
  have h1 := congrArg Fin.init h
  simp only [sig, Fin.init_snoc] at h1
  rw [clamp_of_mem (ball_subset_closedBall hv), clamp_of_mem (ball_subset_closedBall hw)] at h1
  exact (ballHomeo n).symm.injective h1

theorem sig_surj {y : Fin (n + 1) → ℝ} (hy : y ∈ stdSimplex ℝ (Fin (n + 1))) :
    ∃ v ∈ closedBall (0 : Fin n → ℝ) 1, sig v = y := by
  have hsum : ∑ i, Fin.init y i + y (Fin.last n) = 1 := by
    rw [← hy.2, Fin.sum_univ_castSucc]; rfl
  have hz : Fin.init y ∈ corner n :=
    ⟨fun i => hy.1 _, by linarith [hy.1 (Fin.last n)]⟩
  refine ⟨ballHomeo n (Fin.init y), ballHomeo_mem_closedBall hz, ?_⟩
  simp only [sig]
  rw [clamp_of_mem (ballHomeo_mem_closedBall hz), Homeomorph.symm_apply_apply,
    show 1 - ∑ i, Fin.init y i = y (Fin.last n) by linarith, Fin.snoc_init_self]

end Ball

/-! ### Points of the realization -/

open SimplicialFiltration

section Points

variable {J : Type u}

/-- Extension by zero of a function on a finite set of vertices. -/
def ext (F : Finset J) (x : F → ℝ) : J →₀ ℝ :=
  Finsupp.embDomain (Embedding.subtype (· ∈ F)) (Finsupp.equivFunOnFinite.symm x)

theorem ext_apply (F : Finset J) (x : F → ℝ) (j : J) :
    ext F x j = if h : j ∈ F then x ⟨j, h⟩ else 0 := by
  unfold ext
  split_ifs with h
  · exact Finsupp.embDomain_apply_self (Embedding.subtype (· ∈ F)) _ ⟨j, h⟩
  · refine Finsupp.embDomain_of_notMem_range _ _ _ ?_
    rintro ⟨i, rfl⟩
    exact h i.2

theorem ext_apply_mem (F : Finset J) (x : F → ℝ) (i : F) : ext F x i = x i := by
  rw [ext_apply, dite_eq_left_of_eq_true (eq_true i.2)]

theorem ext_sum {M : Type*} [AddCommMonoid M] (F : Finset J) (x : F → ℝ) (g : J → ℝ → M)
    (hg : ∀ j, g j 0 = 0) : (ext F x).sum g = ∑ i : F, g i (x i) := by
  rw [ext, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (fun _ => hg _)]
  rfl

theorem support_ext_subset (F : Finset J) (x : F → ℝ) : (ext F x).support ⊆ F := by
  intro j hj
  by_contra h
  exact (Finsupp.mem_support_iff.1 hj) (by rw [ext_apply, dite_eq_right_of_eq_false (eq_false h)])

theorem ext_restrict {F : Finset J} {x : J →₀ ℝ} (h : x.support ⊆ F) :
    ext F (fun i => x i) = x := by
  ext j
  rw [ext_apply]
  split_ifs with hj
  · rfl
  · exact (Finsupp.notMem_support_iff.1 (fun hm => hj (h hm))).symm

theorem continuous_ext_apply (F : Finset J) (j : J) :
    Continuous fun x : F → ℝ => ext F x j := by
  simp only [ext_apply]
  split_ifs
  exacts [continuous_apply _, continuous_const]

theorem ext_eq_sum (F : Finset J) (x : F → ℝ) :
    ext F x = ∑ i : F, Finsupp.single (i : J) (x i) := by
  calc ext F x = Finsupp.embDomain.addMonoidHom (M := ℝ) (Embedding.subtype (· ∈ F))
        (∑ i, Finsupp.single i (x i)) := by
          rw [ext, Finsupp.equivFunOnFinite_symm_eq_sum]; rfl
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => Finsupp.embDomain_single _ _ _

variable (K : SimplicialFiltration.AbstractSimplicialComplex J)

/-- A point of `P(K)`: finitely supported nonnegative coordinates summing to one, with support a
face of `K`. -/
def IsPoint (x : J →₀ ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ x.sum (fun _ a => a) = 1 ∧ x.support ∈ K.faces

/-- The weak realization `P_w(K)`: the set `P(K)`, later given the final topology of the closed
face simplices. -/
def Pw : Type u := {x : J →₀ ℝ // IsPoint K x}

variable {K}

theorem support_nonempty_of_sum {x : J →₀ ℝ} (h : x.sum (fun _ a => a) = 1) :
    x.support.Nonempty := by
  rw [Finsupp.support_nonempty_iff]
  rintro rfl
  rw [Finsupp.sum_zero_index] at h
  exact zero_ne_one h

/-- A point of a standard simplex on a finite set, as a finitely supported function. -/
theorem ext_isPoint {F : Finset J} (hF : F ∈ K.faces) (y : stdSimplex ℝ F) :
    IsPoint K (ext F y.1) := by
  have hsum : (ext F y.1).sum (fun _ a => a) = 1 := by
    rw [ext_sum _ _ _ (fun _ => rfl)]; exact y.2.2
  refine ⟨fun j => ?_, hsum, K.down_closed hF (support_ext_subset _ _)
    (support_nonempty_of_sum hsum)⟩
  rw [ext_apply]; split_ifs
  exacts [y.2.1 _, le_rfl]

variable (K) in
/-- The closed face simplex `Δ^F → P(K)` of a face `F`. -/
def face (F : Finset J) (hF : F ∈ K.faces) (y : stdSimplex ℝ F) : Pw K :=
  ⟨ext F y.1, ext_isPoint hF y⟩

@[simp] theorem face_val (F : Finset J) (hF : F ∈ K.faces) (y : stdSimplex ℝ F) :
    (face K F hF y).1 = ext F y.1 := rfl

/-- The coordinates on `G` of a point supported in `G`, as a point of the simplex on `G`. -/
def toSimplex {G : Finset J} (x : J →₀ ℝ) (h0 : ∀ j, 0 ≤ x j) (h1 : x.sum (fun _ a => a) = 1)
    (hG : x.support ⊆ G) : stdSimplex ℝ G :=
  ⟨fun i => x i, fun i => h0 _, by
    rw [← h1, Finsupp.sum_of_support_subset _ hG _ (fun _ _ => rfl)]
    exact Finset.sum_coe_sort G (fun j => x j)⟩

theorem ext_toSimplex {G : Finset J} (x : J →₀ ℝ) (h0 : ∀ j, 0 ≤ x j)
    (h1 : x.sum (fun _ a => a) = 1) (hG : x.support ⊆ G) : ext G (toSimplex x h0 h1 hG).1 = x :=
  ext_restrict hG

theorem face_toSimplex {G : Finset J} (hG : G ∈ K.faces) (x : Pw K) (hx : x.1.support ⊆ G) :
    face K G hG (toSimplex x.1 x.2.1 x.2.2.1 hx) = x :=
  Subtype.ext (ext_toSimplex _ _ _ _)

/-! ### The weak topology -/

/-- The final topology of the closed face simplices. -/
instance : TopologicalSpace (Pw K) :=
  ⨆ F : {F : Finset J // F ∈ K.faces},
    TopologicalSpace.coinduced (face K F.1 F.2) inferInstance

theorem continuous_face (F : Finset J) (hF : F ∈ K.faces) : Continuous (face K F hF) :=
  continuous_iff_coinduced_le.2 (le_iSup (fun F : {F : Finset J // F ∈ K.faces} =>
    TopologicalSpace.coinduced (face K F.1 F.2) inferInstance) ⟨F, hF⟩)

theorem isOpen_iff {U : Set (Pw K)} :
    IsOpen U ↔ ∀ F (hF : F ∈ K.faces), IsOpen (face K F hF ⁻¹' U) := by
  show IsOpen[⨆ F : {F : Finset J // F ∈ K.faces}, TopologicalSpace.coinduced _ _] U ↔ _
  rw [isOpen_iSup_iff]
  exact ⟨fun h F hF => h ⟨F, hF⟩, fun h F => h F.1 F.2⟩

theorem isClosed_iff {A : Set (Pw K)} :
    IsClosed A ↔ ∀ F (hF : F ∈ K.faces), IsClosed (face K F hF ⁻¹' A) := by
  show IsClosed[⨆ F : {F : Finset J // F ∈ K.faces}, TopologicalSpace.coinduced _ _] A ↔ _
  rw [isClosed_iSup_iff]
  exact ⟨fun h F hF => isClosed_coinduced.1 (h ⟨F, hF⟩),
    fun h F => isClosed_coinduced.2 (h F.1 F.2)⟩

/-- **Continuity criterion**: a map out of `P_w(K)` is continuous iff it is continuous on every
closed face simplex. -/
theorem continuous_of_face {Y : Type*} [TopologicalSpace Y] {f : Pw K → Y}
    (h : ∀ F (hF : F ∈ K.faces), Continuous (f ∘ face K F hF)) : Continuous f :=
  continuous_iSup_dom.2 fun F => continuous_coinduced_dom.2 (h F.1 F.2)

theorem continuous_coord (j : J) : Continuous fun x : Pw K => x.1 j :=
  continuous_of_face fun F _ => (continuous_ext_apply F j).comp continuous_subtype_val

instance : T2Space (Pw K) :=
  T2Space.of_injective_continuous (f := fun x : Pw K => fun j => x.1 j)
    (fun _ _ h => Subtype.ext (Finsupp.ext (congrFun h))) (continuous_pi continuous_coord)

/-- The empty complex realizes to the empty space. -/
theorem isEmpty_of_faces_eq_empty (h : K.faces = ∅) : IsEmpty (Pw K) :=
  ⟨fun x => by have := x.2.2.2; rw [h] at this; exact this⟩

end Points

/-! ### The CW structure -/

section Cells

variable {J : Type u} (K : SimplicialFiltration.AbstractSimplicialComplex J)

/-- The `n`-cells: the faces with `n + 1` vertices. -/
def Cell (n : ℕ) : Type u := {F : Finset J // F ∈ K.faces ∧ F.card = n + 1}

variable {K} {n : ℕ}

/-- An ordering of the vertices of a cell. -/
def cellOrd (c : Cell K n) : c.1 ≃ Fin (n + 1) := Finset.equivFinOfCardEq c.2.2

/-- The barycentric point of the cell `c` with coordinates `σ v`. -/
def chiS (c : Cell K n) (v : Fin n → ℝ) : stdSimplex ℝ c.1 :=
  ⟨fun i => sig v (cellOrd c i), fun i => (sig_mem v).1 _, by
    rw [← (sig_mem v).2]; exact Equiv.sum_comp (cellOrd c) (sig v)⟩

/-- The characteristic map of the cell `c`. -/
def chi (c : Cell K n) (v : Fin n → ℝ) : Pw K := face K c.1 c.2.1 (chiS c v)

theorem chi_apply (c : Cell K n) (v : Fin n → ℝ) (j : J) :
    (chi c v).1 j = if h : j ∈ c.1 then sig v (cellOrd c ⟨j, h⟩) else 0 := by
  rw [chi, face_val, ext_apply]; rfl

theorem continuous_chi (c : Cell K n) : Continuous (chi c) :=
  (continuous_face _ _).comp (Continuous.subtype_mk
    (continuous_pi fun _ => (continuous_apply _).comp continuous_sig) _)

theorem chi_support_subset (c : Cell K n) (v : Fin n → ℝ) : (chi c v).1.support ⊆ c.1 :=
  support_ext_subset _ _

theorem chi_support_of_ball (c : Cell K n) {v : Fin n → ℝ} (hv : v ∈ ball (0 : Fin n → ℝ) 1) :
    (chi c v).1.support = c.1 := by
  refine Finset.Subset.antisymm (chi_support_subset c v) fun j hj => ?_
  rw [Finsupp.mem_support_iff, chi_apply, dite_eq_left_of_eq_true (eq_true hj)]
  exact (sig_pos hv _).ne'

theorem chi_support_ne_of_sphere (c : Cell K n) {v : Fin n → ℝ}
    (hv : v ∈ sphere (0 : Fin n → ℝ) 1) : (chi c v).1.support ≠ c.1 := by
  obtain ⟨k, hk⟩ := exists_sig_eq_zero hv
  intro h
  have hj : (((cellOrd c).symm k : c.1) : J) ∈ (chi c v).1.support := by
    rw [h]; exact ((cellOrd c).symm k).2
  rw [Finsupp.mem_support_iff, chi_apply, dite_eq_left_of_eq_true (eq_true ((cellOrd c).symm k).2)] at hj
  apply hj
  simpa using hk

theorem chi_injOn (c : Cell K n) : InjOn (chi c) (ball 0 1) := by
  intro v hv w hw h
  refine sig_injOn hv hw (funext fun k => ?_)
  have := congrArg (fun x : Pw K => x.1 ((cellOrd c).symm k : J)) h
  simp only [chi_apply, dite_eq_left_of_eq_true (eq_true ((cellOrd c).symm k).2)] at this
  simpa using this

theorem chi_image_closedBall (c : Cell K n) :
    chi c '' closedBall 0 1 = {x | x.1.support ⊆ c.1} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, -, rfl⟩
    exact chi_support_subset c v
  · let y : Fin (n + 1) → ℝ := fun k => x.1 ((cellOrd c).symm k)
    have hy : y ∈ stdSimplex ℝ (Fin (n + 1)) := by
      refine ⟨fun k => x.2.1 _, ?_⟩
      have := (toSimplex x.1 x.2.1 x.2.2.1 hx).2.2
      rw [← this]
      exact (Equiv.sum_comp (cellOrd c).symm (fun i : c.1 => x.1 i))
    obtain ⟨v, hv, hσ⟩ := sig_surj hy
    refine ⟨v, hv, Subtype.ext (Finsupp.ext fun j => ?_)⟩
    rw [chi_apply]
    split_ifs with hj
    · rw [hσ]; simp [y]
    · exact (Finsupp.notMem_support_iff.1 (fun hm => hj (hx hm))).symm

theorem chi_image_ball (c : Cell K n) :
    chi c '' ball 0 1 = {x | x.1.support = c.1} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact chi_support_of_ball c hv
  · obtain ⟨v, hv, rfl⟩ := (chi_image_closedBall c).symm.subset
      (show x.1.support ⊆ c.1 from (hx : x.1.support = c.1).le)
    refine ⟨v, ?_, rfl⟩
    by_contra hb
    exact chi_support_ne_of_sphere c (CWHEP.ZeroCell.mem_sphere_of_closedBall_not_ball hv hb) hx

theorem chi_disjoint (c : Cell K n) :
    Disjoint (chi c '' ball 0 1) (chi c '' sphere 0 1) := by
  rw [disjoint_left]
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
  exact chi_support_ne_of_sphere c hw (h ▸ chi_support_of_ball c hv)

/-- The cell of a face, of dimension `|F| - 1`. -/
def cellOf {F : Finset J} (hF : F ∈ K.faces) : Cell K (F.card - 1) :=
  ⟨F, hF, by have := (K.nonempty_of_mem hF).card_pos; omega⟩

theorem finite_subcells (F : Finset J) (m : ℕ) : {d : Cell K m | d.1 ⊆ F}.Finite := by
  have : {d : Cell K m | d.1 ⊆ F} ⊆ Subtype.val ⁻¹' (F.powerset : Set (Finset J)) :=
    fun d hd => Finset.mem_coe.2 (Finset.mem_powerset.2 hd)
  exact ((F.powerset.finite_toSet).preimage Subtype.val_injective.injOn).subset this

variable (K) in
/-- **The CW structure on `P_w(K)`**: one cell of dimension `|F| - 1` for every face `F`. -/
instance cwComplex : CWComplex (univ : Set (Pw K)) where
  cell := Cell K
  map n c := CWHEP.ZeroCell.cellPE (chi c) (chi_injOn c)
  source_eq n c := CWHEP.ZeroCell.cellPE_source _ _
  continuousOn n c := (continuous_chi c).continuousOn
  continuousOn_symm n c := CWHEP.ZeroCell.continuousOn_cellPE_symm (chi_injOn c)
    (continuous_chi c).continuousOn (chi_disjoint c)
  pairwiseDisjoint' := by
    rintro ⟨n, c⟩ - ⟨n', c'⟩ - hne
    have hcc : c.1 ≠ c'.1 := by
      intro h
      have hn : n = n' := by have := c.2.2; have := c'.2.2; rw [h] at *; omega
      subst hn
      exact hne (congrArg (Sigma.mk n) (Subtype.ext h))
    rw [Function.onFun, disjoint_left]
    rintro _ hx hx'
    rw [CWHEP.ZeroCell.coe_cellPE, chi_image_ball] at hx hx'
    exact hcc ((hx : _ = c.1).symm.trans hx')
  mapsTo' n c := by
    refine ⟨fun m => (finite_subcells (K := K) c.1 m).toFinset, fun v hv => ?_⟩
    set G := (chi c v).1.support
    have hG : G ∈ K.faces := (chi c v).2.2.2
    have hss : G ⊂ c.1 := Finset.ssubset_iff_subset_ne.2
      ⟨chi_support_subset c v, chi_support_ne_of_sphere c hv⟩
    have hlt := Finset.card_lt_card hss
    have hpos := (K.nonempty_of_mem hG).card_pos
    rw [c.2.2] at hlt
    refine mem_iUnion₂.2 ⟨G.card - 1, by omega, mem_iUnion₂.2 ⟨cellOf hG, ?_, ?_⟩⟩
    · rw [Set.Finite.mem_toFinset]; exact hss.subset
    · rw [CWHEP.ZeroCell.coe_cellPE, chi_image_closedBall]
      exact Finset.Subset.refl G
  closed' A _ h := by
    rw [isClosed_iff]
    intro F hF
    have hA := (h _ (cellOf hF)).preimage (continuous_face F hF)
    rw [CWHEP.ZeroCell.coe_cellPE, chi_image_closedBall, preimage_inter] at hA
    convert hA using 1
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, iff_self_and]
    exact fun _ => support_ext_subset _ _
  union' := by
    refine eq_univ_of_forall fun x => mem_iUnion₂.2 ⟨_, cellOf x.2.2.2, ?_⟩
    rw [CWHEP.ZeroCell.coe_cellPE, chi_image_closedBall]
    exact Finset.Subset.refl x.1.support

theorem cwComplex_cell (n : ℕ) : Topology.CWComplex.cell (univ : Set (Pw K)) n = Cell K n := rfl

theorem cwComplex_map (n : ℕ) (c : Cell K n) :
    ⇑(Topology.CWComplex.map (C := (univ : Set (Pw K))) n c) = chi c := rfl

theorem cwComplex_openCell (n : ℕ) (c : Cell K n) :
    RelCWComplex.openCell (C := (univ : Set (Pw K))) n c = {x | x.1.support = c.1} :=
  chi_image_ball c

theorem cwComplex_closedCell (n : ℕ) (c : Cell K n) :
    RelCWComplex.closedCell (C := (univ : Set (Pw K))) n c = {x | x.1.support ⊆ c.1} :=
  chi_image_closedBall c

end Cells

/-! ### Subcomplexes -/

section Sub

variable {J : Type u} {K L : SimplicialFiltration.AbstractSimplicialComplex J}

/-- The inclusion `P_w(L) → P_w(K)` of a subcomplex `L ≤ K` (identity on coordinates). -/
def incl (hLK : L.faces ⊆ K.faces) (x : Pw L) : Pw K :=
  ⟨x.1, x.2.1, x.2.2.1, hLK x.2.2.2⟩

@[simp] theorem incl_val (hLK : L.faces ⊆ K.faces) (x : Pw L) : (incl hLK x).1 = x.1 := rfl

theorem incl_injective (hLK : L.faces ⊆ K.faces) : Injective (incl hLK) := by
  intro a b h
  have := congrArg Subtype.val h
  exact Subtype.ext this

theorem range_incl (hLK : L.faces ⊆ K.faces) :
    range (incl hLK) = {x : Pw K | x.1.support ∈ L.faces} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩; exact y.2.2.2
  · intro hx; exact ⟨⟨x.1, x.2.1, x.2.2.1, hx⟩, rfl⟩

theorem continuous_incl (hLK : L.faces ⊆ K.faces) : Continuous (incl hLK) :=
  continuous_of_face fun F hF => continuous_face (K := K) F (hLK hF)

/-- Extension by zero of a point of the simplex on `G ⊆ F` to the simplex on `F`. -/
def extend {G F : Finset J} (hGF : G ⊆ F) (z : stdSimplex ℝ G) : stdSimplex ℝ F :=
  toSimplex (ext G z.1) (fun j => by rw [ext_apply]; split_ifs; exacts [z.2.1 _, le_rfl])
    (by rw [ext_sum _ _ _ (fun _ => rfl)]; exact z.2.2) ((support_ext_subset _ _).trans hGF)

theorem continuous_extend {G F : Finset J} (hGF : G ⊆ F) : Continuous (extend hGF) := by
  unfold extend toSimplex
  exact Continuous.subtype_mk (continuous_pi fun i : F =>
    (continuous_ext_apply G (i : J)).comp continuous_subtype_val) _

theorem ext_extend {G F : Finset J} (hGF : G ⊆ F) (z : stdSimplex ℝ G) :
    ext F (extend hGF z).1 = ext G z.1 := ext_toSimplex _ _ _ _

theorem incl_preimage_eq (hLK : L.faces ⊆ K.faces) (C : Set (Pw L)) {F : Finset J}
    (hF : F ∈ K.faces) :
    face K F hF ⁻¹' (incl hLK '' C) =
      ⋃ G : {G : Finset J // G ⊆ F ∧ G ∈ L.faces},
        extend G.2.1 '' (face L G.1 G.2.2 ⁻¹' C) := by
  ext y
  simp only [mem_preimage, mem_image, mem_iUnion]
  constructor
  · rintro ⟨c, hc, hcy⟩
    have hsupp : c.1.support ⊆ F := by
      have := congrArg Subtype.val hcy
      simp only [incl_val, face_val] at this
      rw [this]; exact support_ext_subset _ _
    refine ⟨⟨c.1.support, hsupp, c.2.2.2⟩, toSimplex c.1 c.2.1 c.2.2.1 subset_rfl, ?_, ?_⟩
    · rw [face_toSimplex]; exact hc
    · apply Subtype.ext
      funext i
      have := congrArg (fun x : Pw K => x.1 (i : J)) hcy
      simp only [incl_val, face_val, ext_apply_mem] at this
      show ext c.1.support (toSimplex c.1 c.2.1 c.2.2.1 subset_rfl).1 (i : J) = y.1 i
      rw [ext_toSimplex, this]
  · rintro ⟨G, z, hz, rfl⟩
    refine ⟨face L G.1 G.2.2 z, hz, Subtype.ext ?_⟩
    simp only [incl_val, face_val, ext_extend]

/-- **Subcomplex**: the inclusion `P_w(L) → P_w(K)` is a closed embedding, so `P_w(L)` carries the
subspace topology, which is its own facewise topology. -/
theorem isClosedEmbedding_incl (hLK : L.faces ⊆ K.faces) : IsClosedEmbedding (incl hLK) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_incl hLK)
    (incl_injective hLK) fun C hC => ?_
  rw [isClosed_iff]
  intro F hF
  rw [incl_preimage_eq hLK C hF]
  have : Finite {G : Finset J // G ⊆ F ∧ G ∈ L.faces} :=
    Finite.of_injective (fun G => (⟨G.1, Finset.mem_powerset.2 G.2.1⟩ : F.powerset))
      (fun a b h => by
        have := congrArg Subtype.val h
        exact Subtype.ext this)
  refine isClosed_iUnion_of_finite fun G => ?_
  exact (((isClosed_iff.1 hC) G.1 G.2.2).isCompact.image (continuous_extend G.2.1)).isClosed

/-- **Subcomplex**: `P_w(L)` is the CW subcomplex of `P_w(K)` consisting of the cells of the faces
of `L`. -/
def subcomplex (hLK : L.faces ⊆ K.faces) : CWComplex.Subcomplex (univ : Set (Pw K)) :=
  CWComplex.Subcomplex.mk' _ (range (incl hLK)) (fun n => {c : Cell K n | c.1 ∈ L.faces})
    (by
      intro n c
      rw [cwComplex_closedCell, range_incl]
      intro x hx
      exact L.down_closed c.2 hx (support_nonempty_of_sum x.2.2.1))
    (by
      rw [range_incl]
      ext x
      simp only [mem_iUnion, cwComplex_openCell, mem_ofPred_eq]
      constructor
      · rintro ⟨n, c, hc⟩; rw [hc]; exact c.2
      · intro hx
        exact ⟨_, ⟨cellOf (x.2.2.2 : x.1.support ∈ K.faces), hx⟩, rfl⟩)

theorem subcomplex_carrier (hLK : L.faces ⊆ K.faces) :
    ((subcomplex hLK : CWComplex.Subcomplex (univ : Set (Pw K))) : Set (Pw K)) =
      range (incl hLK) := rfl

end Sub

/-! ### The metric realization -/

section Metric

variable {J : Type u}

/-- The `ℓ¹` norm `Σ_j |x_j|` of a finitely supported function. -/
def l1norm (x : J →₀ ℝ) : ℝ := x.sum fun _ a => |a|

theorem l1norm_eq {x : J →₀ ℝ} {s : Finset J} (h : x.support ⊆ s) :
    l1norm x = ∑ j ∈ s, |x j| :=
  Finsupp.sum_of_support_subset _ h _ (fun _ _ => abs_zero)

theorem abs_le_l1norm (x : J →₀ ℝ) (j : J) : |x j| ≤ l1norm x := by
  by_cases hj : j ∈ x.support
  · rw [l1norm_eq (subset_refl _)]
    exact Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) hj
  · rw [Finsupp.notMem_support_iff.1 hj, abs_zero, l1norm_eq (subset_refl _)]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The `ℓ¹` norm as an additive group norm. -/
def l1AddGroupNorm : AddGroupNorm (J →₀ ℝ) where
  toFun := l1norm
  map_zero' := by simp [l1norm]
  add_le' x y := by
    rw [l1norm_eq (s := x.support ∪ y.support) Finsupp.support_add,
      l1norm_eq (s := x.support ∪ y.support) Finset.subset_union_left,
      l1norm_eq (s := x.support ∪ y.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by
      rw [Finsupp.add_apply]; exact abs_add_le _ _
  neg' x := by
    rw [l1norm_eq (s := x.support) (by rw [Finsupp.support_neg]), l1norm_eq (subset_refl _)]
    simp
  eq_zero_of_map_eq_zero' x h := by
    ext j
    have := abs_le_l1norm x j
    rw [h] at this
    simpa using abs_nonpos_iff.1 this

variable (J) in
/-- The finite-support `ℓ¹` space on `J`. -/
def L1 : Type u := J →₀ ℝ

instance : NormedAddCommGroup (L1 J) :=
  @AddGroupNorm.toNormedAddCommGroup (L1 J) (inferInstanceAs (AddCommGroup (J →₀ ℝ)))
    (l1AddGroupNorm (J := J))

/-- A finitely supported function as an element of `ℓ¹(J)`. -/
def ofFinsupp (x : J →₀ ℝ) : L1 J := x

theorem norm_ofFinsupp (x : J →₀ ℝ) : ‖ofFinsupp x‖ = l1norm x := rfl

theorem ofFinsupp_sub (x y : J →₀ ℝ) : ofFinsupp (x - y) = ofFinsupp x - ofFinsupp y := rfl

theorem ofFinsupp_sum {ι : Type*} (s : Finset ι) (f : ι → J →₀ ℝ) :
    ofFinsupp (∑ i ∈ s, f i) = ∑ i ∈ s, ofFinsupp (f i) :=
  map_sum (⟨⟨ofFinsupp, rfl⟩, fun _ _ => rfl⟩ : (J →₀ ℝ) →+ L1 J) f s

/-- The singleton embedding `ℝ → ℓ¹(J)` at a vertex is an isometry. -/
theorem isometry_single (j : J) : Isometry fun a : ℝ => ofFinsupp (Finsupp.single j a) := by
  refine Isometry.of_dist_eq fun a b => ?_
  rw [dist_eq_norm, ← ofFinsupp_sub, norm_ofFinsupp, ← Finsupp.single_sub, l1norm,
    Finsupp.sum_single_index abs_zero, Real.dist_eq]

variable (K : SimplicialFiltration.AbstractSimplicialComplex J)

/-- The metric realization `P_m(K)`: the same set `P(K)`, as a metric subspace of `ℓ¹(J)`. -/
def Pm : Type u := {x : L1 J // IsPoint K x}

instance : MetricSpace (Pm K) := inferInstanceAs (MetricSpace {x : L1 J // IsPoint K x})

/-- `P_w(K)` and `P_m(K)` have the same underlying set. -/
def toPm : Pw K ≃ Pm K := Equiv.refl _

theorem toPm_val (x : Pw K) : ((toPm K x).1 : J →₀ ℝ) = x.1 := rfl

/-- **The identity `P_w(K) → P_m(K)` is continuous.** -/
theorem continuous_toPm : Continuous (toPm K) := by
  refine continuous_of_face fun F hF => ?_
  refine Continuous.subtype_mk (p := fun x : L1 J => IsPoint K x) ?_ _
  have : (fun y : stdSimplex ℝ F => ((toPm K (face K F hF y)).1 : L1 J)) =
      fun y => ∑ i : F, ofFinsupp (Finsupp.single (i : J) (y.1 i)) := by
    funext y
    rw [← ofFinsupp_sum]
    exact ext_eq_sum F y.1
  refine this ▸ continuous_finsetSum _ fun i _ =>
    (isometry_single (i : J)).continuous.comp ((continuous_apply i).comp continuous_subtype_val)

end Metric

end StableAdams.ArithmeticFractureSquare.Realization
