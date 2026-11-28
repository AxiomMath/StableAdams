module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Points
import Mathlib.Tactic.Lemma
import StableAdams.Topology.CWComplex.Classical.CompactHausdorffPushout
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Finite
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cell normal form of points of a realization

Every point of `|K|` is `simplex y w` for a nondegenerate simplex `y` and interior barycentric
coordinates `w` (all positive), and this representation is unique
(`exists_canon`, `canon_unique`). Uniqueness is proved through Mathlib's skeletal pushouts:
the point lies in the realized `(k+1)`-skeleton but not the `k`-skeleton, and in the attaching
pushout it lies on the interior of exactly one cell.

This is the realization form of the degeneracy normal form of a simplex.
-/

open CategoryTheory Limits Opposite Topology Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace CellForm

open RealizationPiZero ChainCoupling FiniteRealization ClosedMono SSet
  SSet.relativeCellComplexOfMono

/-! ### Topological pushout facts -/

section Pushout

variable {A B C P : TopCat.{u}} {t : A ⟶ C} {l : A ⟶ B} {r : C ⟶ P} {b : B ⟶ P}

lemma exists_of_isPushout (h : IsPushout t l r b) (hl : Function.Injective l) (x : B) (c : C)
    (he : b x = r c) : ∃ a, l a = x ∧ t a = c := by
  have hT := h.map (forget TopCat.{u})
  have hpb := Types.isPullback_of_isPushout hT.flip (show Function.Injective
    ((forget TopCat.{u}).map l) from hl)
  rw [Types.isPullback_iff] at hpb
  exact hpb.2.2 x c he

lemma eq_or_of_isPushout (h : IsPushout t l r b) (hl : Function.Injective l) (x x' : B)
    (he : b x = b x') : x = x' ∨ ∃ a a', l a = x ∧ l a' = x' ∧ t a = t a' :=
  Attach.types_inl_inl_of_isPushout (h.map (forget TopCat.{u})) hl x x' he

end Pushout

/-! ### Interior points -/

lemma not_mem_range_boundary {k : ℕ} (w : stdSimplex ℝ (Fin (k + 1))) (hw : ∀ i, 0 < w i) :
    stdSimplexHomeo.{u} k w ∉ Set.range (SSet.toTop.map (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι) := by
  rintro ⟨q, hq⟩
  obtain ⟨m, s', t', rfl⟩ := exists_simplex q
  rw [toTop_ι_simplex] at hq
  have hb := (stdSimplexHomeo k).injective hq
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range s'.1).1 s'.2
  have h0 : w j = 0 := by
    rw [← hb]
    exact map_apply_eq_zero _ fun i hi => hj ⟨i, hi⟩
  exact (hw j).ne' h0

lemma toTop_yonedaEquiv_symm {K : SSet.{u}} {k : ℕ} (y : K _⦋k⦌) (w : stdSimplex ℝ (Fin (k + 1))) :
    SSet.toTop.map (SSet.yonedaEquiv.symm y) (stdSimplexHomeo k w) = simplex y w :=
  (simplex_apply y w).symm

/-! ### Existence of the normal form -/

lemma map_pos_of_epi {m k : ℕ} (π : ⦋m⦌ ⟶ ⦋k⦌) [Epi π] (w : stdSimplex ℝ (Fin (m + 1)))
    (hw : ∀ i, 0 < w i) (j : Fin (k + 1)) : 0 < stdSimplex.map π.toOrderHom w j := by
  have hs : Function.Surjective π.toOrderHom := SimplexCategory.epi_iff_surjective.1 inferInstance
  obtain ⟨i, rfl⟩ := hs j
  exact lt_of_lt_of_le (hw i) (le_map_apply _ w i)

/-- Every point of `|K|` coming from `simplex s t` is `simplex y w` for a nondegenerate face `y`
of `s` and interior coordinates `w`. -/
theorem exists_canon {K : SSet.{u}} {n : ℕ} (s : K _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    ∃ (k : ℕ) (y : K.nonDegenerate k) (w : stdSimplex ℝ (Fin (k + 1))) (θ : ⦋k⦌ ⟶ ⦋n⦌),
      (∀ i, 0 < w i) ∧ simplex s t = simplex y.1 w ∧ K.map θ.op s = y.1 := by
  let e : ⦋gDim t⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk (gEnum t).toOrderHom
  have h1 : simplex s t = simplex (K.map e.op s) (gWeights t) := by
    rw [simplex_map]
    exact congrArg _ (map_gEnum_gWeights t).symm
  obtain ⟨k, π, _, y, hy⟩ := K.exists_nonDegenerate (K.map e.op s)
  have : IsSplitEpi π := isSplitEpi_of_epi π
  refine ⟨k, y, stdSimplex.map π.toOrderHom (gWeights t), section_ π ≫ e,
    map_pos_of_epi π _ (gEnum_pos t), ?_, ?_⟩
  · rw [h1, hy, simplex_map]
  · rw [op_comp, Functor.map_comp_apply, hy, ← Functor.map_comp_apply, ← op_comp,
      IsSplitEpi.id, op_id, Functor.map_id_apply]

/-! ### Uniqueness through the skeletal pushouts -/

section Unique

variable (K : SSet.{u})

/-- The realized skeleton inclusion `|K^{<n}| → |K|`. -/
noncomputable abbrev skel (n : ℕ) :
    |(skeletonOfMono (⊥ : K.Subcomplex).ι n : SSet.{u})| ⟶ |K| :=
  SSet.toTop.map (skeletonOfMono (⊥ : K.Subcomplex).ι n).ι

lemma injective_skel (n : ℕ) : Function.Injective (skel K n) :=
  (isClosedEmbedding_toTop_map _).injective

lemma range_skel_mono {m n : ℕ} (h : m ≤ n) : Set.range (skel K m) ⊆ Set.range (skel K n) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨SSet.toTop.map (Subcomplex.homOfLE ((skeletonOfMono (⊥ : K.Subcomplex).ι).monotone h)) x,
    ?_⟩
  change (SSet.toTop.map _ ≫ SSet.toTop.map _) x = _
  rw [← Functor.map_comp, Subcomplex.homOfLE_ι]

variable {K}

lemma skel_r (k : ℕ) (q) : skel K (k + 1) (SSet.toTop.map (r (⊥ : K.Subcomplex).ι k) q) =
    skel K k q := by
  change (SSet.toTop.map _ ≫ SSet.toTop.map _) q = _
  rw [← Functor.map_comp, Subcomplex.homOfLE_ι]

lemma skel_b_ι (k : ℕ) (c : Cell (⊥ : K.Subcomplex).ι k) (p : |(Δ[k] : SSet.{u})|) :
    skel K (k + 1) (SSet.toTop.map (b (⊥ : K.Subcomplex).ι k)
      (SSet.toTop.map c.ιSigmaStdSimplex p)) = SSet.toTop.map c.map p := by
  change (SSet.toTop.map _ ≫ SSet.toTop.map _ ≫ SSet.toTop.map _) p = _
  rw [← Functor.map_comp, ← Functor.map_comp, Cell.ι_b_ι]

lemma toTop_l_ι (k : ℕ) (c : Cell (⊥ : K.Subcomplex).ι k) (q : |(∂Δ[k] : SSet.{u})|) :
    SSet.toTop.map (l (⊥ : K.Subcomplex).ι k) (SSet.toTop.map c.ιSigmaBoundary q) =
      SSet.toTop.map c.ιSigmaStdSimplex (SSet.toTop.map (∂Δ[k]).ι q) := by
  have := ConcreteCategory.congr_hom (congrArg SSet.toTop.map (Cell.ι_l c)) q
  simp only [Functor.map_comp] at this
  exact this

lemma ι_eq_ι {k : ℕ} {c c' : Cell (⊥ : K.Subcomplex).ι k} {p p' : |(Δ[k] : SSet.{u})|}
    (h : SSet.toTop.map c.ιSigmaStdSimplex p = SSet.toTop.map c'.ιSigmaStdSimplex p') :
    c = c' ∧ p = p' := by
  let hc := isColimitOfPreserves SSet.toTop
    (colimit.isColimit (Discrete.functor fun _ : Cell (⊥ : K.Subcomplex).ι k => (Δ[k] : SSet.{u})))
  have h' := congrArg (hc.desc (sigmaCocone _)) h
  have e1 := desc_sigma_apply hc ⟨c⟩ p
  have e2 := desc_sigma_apply hc ⟨c'⟩ p'
  replace h' := (e1.symm.trans h').trans e2
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h'
  exact ⟨rfl, eq_of_heq h2⟩

lemma not_mem_range_l {k : ℕ} (c : Cell (⊥ : K.Subcomplex).ι k) {p : |(Δ[k] : SSet.{u})|}
    (hp : p ∉ Set.range (SSet.toTop.map (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι)) :
    SSet.toTop.map c.ιSigmaStdSimplex p ∉ Set.range (SSet.toTop.map (l (⊥ : K.Subcomplex).ι k)) := by
  rintro ⟨a, ha⟩
  let hc := isColimitOfPreserves SSet.toTop
    (colimit.isColimit (Discrete.functor fun _ : Cell (⊥ : K.Subcomplex).ι k =>
      (∂Δ[k] : SSet.{u})))
  obtain ⟨⟨d⟩, q, rfl⟩ := jointly_surjective hc a
  have := (toTop_l_ι k d q).symm.trans ha
  obtain ⟨-, rfl⟩ := ι_eq_ι this
  exact hp ⟨q, rfl⟩

lemma not_mem_range_skel {k : ℕ} (c : Cell (⊥ : K.Subcomplex).ι k) {p : |(Δ[k] : SSet.{u})|}
    (hp : p ∉ Set.range (SSet.toTop.map (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι)) :
    SSet.toTop.map c.map p ∉ Set.range (skel K k) := by
  rintro ⟨q, hq⟩
  rw [← skel_r, ← skel_b_ι] at hq
  have he := (injective_skel K (k + 1) hq).symm
  obtain ⟨a, ha, -⟩ := exists_of_isPushout ((isPushout (⊥ : K.Subcomplex).ι k).map SSet.toTop)
    (isClosedEmbedding_toTop_l _ k).injective _ _ he
  exact not_mem_range_l c hp ⟨a, ha⟩

/-- The cell of `K` attached to a nondegenerate simplex. -/
def cellOf {k : ℕ} (y : K.nonDegenerate k) : Cell (⊥ : K.Subcomplex).ι k where
  simplex := y.1
  nonDegenerate := y.2
  notMem := by
    rintro ⟨⟨z, hz⟩, -⟩
    simp at hz

lemma simplex_eq_skel {k : ℕ} (y : K.nonDegenerate k) (w : stdSimplex ℝ (Fin (k + 1))) :
    simplex y.1 w = skel K (k + 1) (SSet.toTop.map (b (⊥ : K.Subcomplex).ι k)
      (SSet.toTop.map (cellOf y).ιSigmaStdSimplex (stdSimplexHomeo k w))) := by
  rw [skel_b_ι]
  exact (toTop_yonedaEquiv_symm y.1 w).symm

lemma simplex_not_mem_range_skel {k : ℕ} (y : K.nonDegenerate k) (w : stdSimplex ℝ (Fin (k + 1)))
    (hw : ∀ i, 0 < w i) : simplex y.1 w ∉ Set.range (skel K k) := by
  rw [← toTop_yonedaEquiv_symm]
  exact not_mem_range_skel (cellOf y) (not_mem_range_boundary w hw)

/-- **Uniqueness of the cell normal form.** -/
theorem canon_unique {k k' : ℕ} (y : K.nonDegenerate k) (y' : K.nonDegenerate k')
    (w : stdSimplex ℝ (Fin (k + 1))) (w' : stdSimplex ℝ (Fin (k' + 1))) (hw : ∀ i, 0 < w i)
    (hw' : ∀ i, 0 < w' i) (h : simplex y.1 w = simplex y'.1 w') :
    k = k' ∧ HEq y y' ∧ HEq w w' := by
  rcases lt_trichotomy k k' with hlt | rfl | hgt
  · refine absurd ?_ (simplex_not_mem_range_skel y' w' hw')
    rw [← h, simplex_eq_skel]
    exact range_skel_mono K hlt ⟨_, rfl⟩
  · refine ⟨rfl, ?_⟩
    have he := injective_skel K (k + 1) ((simplex_eq_skel y w).symm.trans
      (h.trans (simplex_eq_skel y' w')))
    rcases eq_or_of_isPushout ((isPushout (⊥ : K.Subcomplex).ι k).map SSet.toTop)
      (isClosedEmbedding_toTop_l _ k).injective _ _ he with he' | ⟨a, -, ha, -, -⟩
    · obtain ⟨hc, hp⟩ := ι_eq_ι he'
      have hy : y = y' := Subtype.ext (congrArg Cell.simplex hc)
      subst hy
      exact ⟨HEq.rfl, heq_of_eq ((stdSimplexHomeo k).injective hp)⟩
    · exact absurd ⟨a, ha⟩ (not_mem_range_l (cellOf y) (not_mem_range_boundary w hw))
  · refine absurd ?_ (simplex_not_mem_range_skel y w hw)
    rw [h, simplex_eq_skel]
    exact range_skel_mono K hgt ⟨_, rfl⟩

end Unique

end CellForm

end StableAdams.GammaSpaceHomotopyTheory
