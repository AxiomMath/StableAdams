module

public import StableAdams.AlgebraicTopology.SimplicialComplex.Realization.WeakTopology
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.SubcomplexIntersection
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CellNormalForm
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The order complex of a poset and the realization of its nerve

For a partially ordered set `P` (of arbitrary cardinality, possibly empty), let `K(P)` be its
order complex (faces = nonempty finite chains) and `NP` its nerve. There is a homeomorphism
of actual ordinary topologies

  `homeo P : Pw (orderComplex P) ≃ₜ |NP|`   (`|NP| = SSet.toTop.obj (nerve P)`).

* `toNerve x` is the characteristic simplex of the strictly increasing enumeration of the
  support of `x`, with the coordinates of `x` as barycentric weights; more generally, on any
  closed face simplex, `toNerve` is the characteristic simplex of the increasing enumeration of
  the chain, with the coordinates on that chain (`toNerve_eq_simplex`, extra zero coordinates
  being face relations).
* `fromNerve (simplex s t)` is the fibre-sum vector `x(p) = Σ_{i : s.obj i = p} t i`
  (`fromNerve_simplex`).
* Continuity: `toNerve` is continuous on every closed face simplex (final topology of `Pw`),
  `fromNerve` is continuous on every characteristic simplex (`isClosed_iff_simplex`).
* For a full subposet `Q : Set P`, `fullSub Q` is the full subcomplex of `K(P)` and `nerveSub Q`
  the simplicial subset of `NP` of simplices with all vertices in `Q`; `homeo P` carries
  `range (incl _)` onto `range (SSet.toTop.map (nerveSub Q).ι)` (both closed), the restriction is
  the homeomorphism `homeoSub Q` of the intrinsic realizations.
* Nothing assumes `P` nonempty.
-/

open CategoryTheory Opposite Simplicial Set Topology Function

open scoped Classical

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.OrderComplexNerve

open StableAdams.ArithmeticFractureSquare.SimplicialFiltration StableAdams.ArithmeticFractureSquare.Realization
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.CellForm StableAdams.GammaSpaceHomotopyTheory.CompactFactor

/-! ### Fibre sums -/

section FibreSum

variable {P : Type u} {ι : Type*} [Fintype ι]

/-- The fibre-sum vector `p ↦ Σ_{i : f i = p} t i` of weights `t` on a finite family of vertices
`f`. -/
def fibreSum (f : ι → P) (t : ι → ℝ) : P →₀ ℝ := ∑ i, Finsupp.single (f i) (t i)

theorem fibreSum_apply (f : ι → P) (t : ι → ℝ) (p : P) :
    fibreSum f t p = ∑ i with f i = p, t i := by
  simp only [fibreSum, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_filter]

theorem fibreSum_apply_of_injective {f : ι → P} (hf : Injective f) (t : ι → ℝ) (i : ι) :
    fibreSum f t (f i) = t i := by
  rw [fibreSum_apply, Finset.sum_eq_single i]
  · intro j hj hji
    exact absurd (hf (Finset.mem_filter.1 hj).2) hji
  · intro h
    exact absurd (by simp) h

theorem fibreSum_apply_eq_zero (f : ι → P) (t : ι → ℝ) {p : P} (hp : p ∉ range f) :
    fibreSum f t p = 0 := by
  rw [fibreSum_apply]
  exact Finset.sum_eq_zero fun i hi => absurd ⟨i, (Finset.mem_filter.1 hi).2⟩ hp

theorem support_fibreSum_subset (f : ι → P) (t : ι → ℝ) :
    ((fibreSum f t).support : Set P) ⊆ range f := fun p hp => by
  by_contra h
  exact (Finsupp.mem_support_iff.1 hp) (fibreSum_apply_eq_zero f t h)

theorem fibreSum_nonneg (f : ι → P) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (p : P) :
    0 ≤ fibreSum f t p := by
  rw [fibreSum_apply]
  exact Finset.sum_nonneg fun i _ => ht i

theorem fibreSum_sum (f : ι → P) (t : ι → ℝ) :
    (fibreSum f t).sum (fun _ a => a) = ∑ i, t i := by
  rw [fibreSum, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index rfl

variable [PartialOrder P]

theorem isPoint_fibreSum {f : ι → P} (hf : IsChain (· ≤ ·) (range f)) (t : stdSimplex ℝ ι) :
    IsPoint (orderComplex P) (fibreSum f t) := by
  have h1 : (fibreSum f t).sum (fun _ a => a) = 1 := by
    rw [fibreSum_sum]; exact t.2.2
  exact ⟨fibreSum_nonneg f t.2.1, h1, support_nonempty_of_sum h1,
    hf.mono (support_fibreSum_subset f t)⟩

end FibreSum

variable {P : Type u} [PartialOrder P]

/-! ### The inverse formula: fibre sums of represented simplices -/

/-- The point of `P_w(K(P))` of a represented simplex `(s; t)`: the fibre-sum vector
`x(p) = Σ_{i : s.obj i = p} t i`. -/
def ofSimplex {n : ℕ} (s : (nerve P) _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    Pw (orderComplex P) :=
  ⟨fibreSum s.obj t, isPoint_fibreSum (nerve_obj_monotone s).isChain_range t⟩

@[simp] theorem ofSimplex_val {n : ℕ} (s : (nerve P) _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    (ofSimplex s t).1 = fibreSum s.obj t := rfl

theorem support_ofSimplex_subset {n : ℕ} (s : (nerve P) _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    ((ofSimplex s t).1.support : Set P) ⊆ range s.obj :=
  support_fibreSum_subset _ _

/-- `t ↦ ofSimplex s t` is a finite linear summation into the closed face simplex of the vertex
set of `s`, followed by the face map; hence continuous. -/
theorem continuous_ofSimplex {n : ℕ} (s : (nerve P) _⦋n⦌) : Continuous (ofSimplex s) := by
  have hF := nerveFace_mem s
  have hsub : ∀ t : stdSimplex ℝ (Fin (n + 1)), (ofSimplex s t).1.support ⊆ nerveFace s :=
    fun t p hp => by
      rw [← Finset.mem_coe, coe_nerveFace]
      exact support_ofSimplex_subset s t hp
  have : ofSimplex s = fun t => face _ _ hF (toSimplex (ofSimplex s t).1 (ofSimplex s t).2.1
      (ofSimplex s t).2.2.1 (hsub t)) :=
    funext fun t => (face_toSimplex hF _ (hsub t)).symm
  rw [this]
  unfold toSimplex
  refine (continuous_face _ hF).comp (Continuous.subtype_mk (continuous_pi fun q => ?_) _)
  simp only [ofSimplex_val, fibreSum_apply]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val

theorem ofSimplex_congr {n n' : ℕ} (hn : n = n') {s : (nerve P).nonDegenerate n}
    {s' : (nerve P).nonDegenerate n'} {w : stdSimplex ℝ (Fin (n + 1))}
    {w' : stdSimplex ℝ (Fin (n' + 1))} (hs : HEq s s') (hw : HEq w w') :
    ofSimplex s.1 w = ofSimplex s'.1 w' := by
  subst hn
  cases eq_of_heq hs
  cases eq_of_heq hw
  rfl

/-! ### Increasing enumerations of chains -/

/-- Every face of the order complex (a nonempty finite chain) is the vertex set of a strictly
increasing simplex of the nerve. -/
theorem exists_enum {F : Finset P} (hF : F ∈ (orderComplex P).faces) :
    ∃ (n : ℕ) (e : (nerve P) _⦋n⦌), StrictMono e.obj ∧ range e.obj = (F : Set P) := by
  have hcard : F.card = F.card - 1 + 1 := (Nat.sub_add_cancel hF.1.card_pos).symm
  obtain ⟨⟨s, hs⟩, h⟩ := (bijective_nerveFace (P := P) (n := F.card - 1)).2 ⟨F, hF, hcard⟩
  refine ⟨_, s, (nerve_nonDegenerate_iff_strictMono s).1 hs, ?_⟩
  rw [← coe_nerveFace]
  exact congrArg (fun x => (x.1 : Set P)) h

/-- The coordinates of `x` on a strictly increasing chain `e` containing its support. -/
def coordsOn (x : Pw (orderComplex P)) {n : ℕ} (e : (nerve P) _⦋n⦌)
    (he : Function.Injective e.obj)
    (hx : (x.1.support : Set P) ⊆ range e.obj) : stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun j => x.1 (e.obj j), fun _ => x.2.1 _, by
    have hs : x.1.support ⊆ Finset.univ.image e.obj := fun p hp => by
      obtain ⟨j, rfl⟩ := hx hp
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rw [← x.2.2.1, Finsupp.sum_of_support_subset _ hs _ (fun _ _ => rfl),
      Finset.sum_image fun i _ j _ h => he h]⟩

theorem coordsOn_apply (x : Pw (orderComplex P)) {n : ℕ} (e : (nerve P) _⦋n⦌)
    (he : Function.Injective e.obj) (hx : (x.1.support : Set P) ⊆ range e.obj) (j : Fin (n + 1)) :
    coordsOn x e he hx j = x.1 (e.obj j) := rfl

/-- The dimension of the support simplex of `x`. -/
def dimOf (x : Pw (orderComplex P)) : ℕ := (exists_enum x.2.2.2).choose

/-- The strictly increasing enumeration of the support of `x` (the ordered support). -/
def enumOf (x : Pw (orderComplex P)) : (nerve P) _⦋dimOf x⦌ :=
  (exists_enum x.2.2.2).choose_spec.choose

theorem enumOf_strictMono (x : Pw (orderComplex P)) : StrictMono (enumOf x).obj :=
  (exists_enum x.2.2.2).choose_spec.choose_spec.1

theorem range_enumOf (x : Pw (orderComplex P)) :
    range (enumOf x).obj = (x.1.support : Set P) :=
  (exists_enum x.2.2.2).choose_spec.choose_spec.2

theorem enumOf_nonDegenerate (x : Pw (orderComplex P)) :
    enumOf x ∈ (nerve P).nonDegenerate (dimOf x) :=
  (nerve_nonDegenerate_iff_strictMono _).2 (enumOf_strictMono x)

/-- The (positive) weights of `x` on its ordered support. -/
def weightsOf (x : Pw (orderComplex P)) : stdSimplex ℝ (Fin (dimOf x + 1)) :=
  coordsOn x (enumOf x) (enumOf_strictMono x).injective (range_enumOf x).symm.subset

theorem weightsOf_pos (x : Pw (orderComplex P)) (j : Fin (dimOf x + 1)) : 0 < weightsOf x j := by
  have : (enumOf x).obj j ∈ x.1.support := by
    rw [← Finset.mem_coe, ← range_enumOf]
    exact mem_range_self j
  exact lt_of_le_of_ne (x.2.1 _) (Ne.symm (Finsupp.mem_support_iff.1 this))

theorem fibreSum_enumOf (x : Pw (orderComplex P)) :
    fibreSum (enumOf x).obj (weightsOf x) = x.1 := by
  ext p
  by_cases hp : p ∈ range (enumOf x).obj
  · obtain ⟨j, rfl⟩ := hp
    rw [fibreSum_apply_of_injective (enumOf_strictMono x).injective]
    rfl
  · rw [fibreSum_apply_eq_zero _ _ hp]
    rw [range_enumOf, Finset.mem_coe] at hp
    exact (Finsupp.notMem_support_iff.1 hp).symm

theorem ofSimplex_enumOf (x : Pw (orderComplex P)) : ofSimplex (enumOf x) (weightsOf x) = x :=
  Subtype.ext (fibreSum_enumOf x)

/-! ### The forward map -/

/-- **The forward map** `h_P : P_w(K(P)) → |NP|`: the characteristic simplex of the ordered
support, with the coordinates as barycentric weights. -/
def toNerve (x : Pw (orderComplex P)) : SSet.toTop.obj (nerve P) :=
  simplex (enumOf x) (weightsOf x)

/-- If the vertices of `s` lie in the range of a strictly increasing `e`, then `(s; t)` and
`(e; u)` represent the same point, where `u` is the fibre sum of `t` read off on `e`. -/
theorem simplex_eq_simplex_of_range_subset {m n : ℕ} (s : (nerve P) _⦋n⦌)
    (e : (nerve P) _⦋m⦌) (he : StrictMono e.obj) (hr : range s.obj ⊆ range e.obj)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    ∃ u : stdSimplex ℝ (Fin (m + 1)), simplex s t = simplex e u ∧
      ∀ j, u j = fibreSum s.obj t (e.obj j) := by
  choose π hπ using fun i => hr (mem_range_self i)
  have hmono : Monotone π := fun i i' h => he.le_iff_le.1 (by
    rw [hπ, hπ]; exact nerve_obj_monotone s h)
  let θ : ⦋n⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk ⟨π, hmono⟩
  have hs : (nerve P).map θ.op e = s := nerve_ext (funext hπ)
  refine ⟨stdSimplex.map π t, ?_, fun j => ?_⟩
  · rw [← hs, simplex_map]
    rfl
  · rw [ChainCoupling.map_apply, fibreSum_apply]
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
    rw [← hπ i, he.injective.eq_iff]

/-- **Formula for `h_P` on a closed face simplex.** For any strictly increasing chain `e`
containing the support of `x`, `h_P x` is the characteristic simplex of `e` with the coordinates
of `x` on `e` (extra zero coordinates are face relations). -/
theorem toNerve_eq_simplex (x : Pw (orderComplex P)) {n : ℕ} (e : (nerve P) _⦋n⦌)
    (he : StrictMono e.obj) (hx : (x.1.support : Set P) ⊆ range e.obj) :
    toNerve x = simplex e (coordsOn x e he.injective hx) := by
  obtain ⟨u, hu, hu'⟩ := simplex_eq_simplex_of_range_subset (enumOf x) e he
    ((range_enumOf x).trans_subset hx) (weightsOf x)
  rw [toNerve, hu]
  congr 1
  apply Subtype.ext
  funext j
  exact (hu' j).trans (by rw [fibreSum_enumOf]; rfl)

/-- **`h_P ∘ h_P⁻¹ = id` on represented simplices**: every represented simplex reduces to its
positive strictly increasing form. -/
theorem toNerve_ofSimplex {n : ℕ} (s : (nerve P) _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    toNerve (ofSimplex s t) = simplex s t := by
  obtain ⟨m, r, hr, hrr⟩ := exists_enum (nerveFace_mem s)
  rw [coe_nerveFace] at hrr
  have hx : ((ofSimplex s t).1.support : Set P) ⊆ range r.obj :=
    (support_ofSimplex_subset s t).trans hrr.symm.subset
  obtain ⟨u, hu, hu'⟩ := simplex_eq_simplex_of_range_subset s r hr hrr.symm.subset t
  rw [toNerve_eq_simplex _ r hr hx, hu]
  congr 1
  apply Subtype.ext
  funext j
  exact (hu' j).symm

theorem toNerve_injective : Injective (toNerve (P := P)) := by
  intro x y h
  obtain ⟨hd, hs, hw⟩ := canon_unique ⟨enumOf x, enumOf_nonDegenerate x⟩
    ⟨enumOf y, enumOf_nonDegenerate y⟩ (weightsOf x) (weightsOf y) (weightsOf_pos x)
    (weightsOf_pos y) h
  calc x = ofSimplex (enumOf x) (weightsOf x) := (ofSimplex_enumOf x).symm
    _ = ofSimplex (enumOf y) (weightsOf y) := ofSimplex_congr hd hs hw
    _ = y := ofSimplex_enumOf y

/-! ### The inverse map -/

/-- **The inverse map** `h_P⁻¹ : |NP| → P_w(K(P))`: the fibre sum of a chosen representing
simplex (well defined by `fromNerve_simplex`). -/
def fromNerve (z : SSet.toTop.obj (nerve P)) : Pw (orderComplex P) :=
  ofSimplex (exists_simplex z).choose_spec.choose (exists_simplex z).choose_spec.choose_spec.choose

theorem toNerve_fromNerve (z : SSet.toTop.obj (nerve P)) : toNerve (fromNerve z) = z :=
  (toNerve_ofSimplex _ _).trans (exists_simplex z).choose_spec.choose_spec.choose_spec

theorem fromNerve_toNerve (x : Pw (orderComplex P)) : fromNerve (toNerve x) = x :=
  toNerve_injective (toNerve_fromNerve _)

/-- **Formula for `h_P⁻¹`**: a represented simplex goes to its fibre-sum vector. -/
theorem fromNerve_simplex {n : ℕ} (s : (nerve P) _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    fromNerve (simplex s t) = ofSimplex s t :=
  toNerve_injective (by rw [toNerve_fromNerve, toNerve_ofSimplex])

/-! ### Continuity and the homeomorphism -/

theorem continuous_toNerve : Continuous (toNerve (P := P)) := by
  refine continuous_of_face fun F hF => ?_
  obtain ⟨n, e, he, hr⟩ := exists_enum hF
  have hx : ∀ y, ((face _ F hF y).1.support : Set P) ⊆ range e.obj := fun y =>
    (Finset.coe_subset.2 (support_ext_subset _ _)).trans hr.symm.subset
  have : toNerve ∘ face _ F hF =
      fun y => simplex e (coordsOn (face _ F hF y) e he.injective (hx y)) :=
    funext fun y => toNerve_eq_simplex _ e he (hx y)
  rw [this]
  unfold coordsOn
  refine (simplex e).continuous.comp (Continuous.subtype_mk (continuous_pi fun j => ?_) _)
  exact (continuous_ext_apply F (e.obj j)).comp continuous_subtype_val

theorem continuous_fromNerve : Continuous (fromNerve (P := P)) := by
  refine continuous_iff_isClosed.2 fun A hA => (isClosed_iff_simplex _).2 fun n s => ?_
  have : simplex s ⁻¹' (fromNerve ⁻¹' A) = ofSimplex s ⁻¹' A := by
    ext t
    simp only [mem_preimage, fromNerve_simplex]
  rw [this]
  exact hA.preimage (continuous_ofSimplex s)

variable (P) in
/-- **The homeomorphism** `h_P : P_w(K(P)) ≃ₜ |NP|`. -/
def homeo : Pw (orderComplex P) ≃ₜ SSet.toTop.obj (nerve P) where
  toFun := toNerve
  invFun := fromNerve
  left_inv := fromNerve_toNerve
  right_inv := toNerve_fromNerve
  continuous_toFun := continuous_toNerve
  continuous_invFun := continuous_fromNerve

@[simp] theorem homeo_apply (x : Pw (orderComplex P)) : homeo P x = toNerve x := rfl

@[simp] theorem homeo_symm_apply (z : SSet.toTop.obj (nerve P)) :
    (homeo P).symm z = fromNerve z := rfl

/-! ### Full subposets -/

/-- The simplicial subset of `NP` of simplices with all vertices in `Q`. -/
def nerveSub (Q : Set P) : (nerve P).Subcomplex where
  obj _ := {s | ∀ i, s.obj i ∈ Q}
  map _ _ hs _ := hs _

theorem mem_nerveSub {Q : Set P} {n : ℕ} (s : (nerve P) _⦋n⦌) :
    s ∈ (nerveSub Q).obj (op ⦋n⦌) ↔ ∀ i, s.obj i ∈ Q := Iff.rfl

/-- The full subcomplex of `K(P)` on `Q`: chains contained in `Q`. -/
def fullSub (Q : Set P) : SimplicialFiltration.AbstractSimplicialComplex P where
  faces := {F | F ∈ (orderComplex P).faces ∧ (F : Set P) ⊆ Q}
  nonempty_of_mem _ h := h.1.1
  down_closed _ _ hs hts ht :=
    ⟨(orderComplex P).down_closed hs.1 hts ht, (Finset.coe_subset.2 hts).trans hs.2⟩

theorem mem_fullSub_faces {Q : Set P} {F : Finset P} :
    F ∈ (fullSub Q).faces ↔ F ∈ (orderComplex P).faces ∧ (F : Set P) ⊆ Q := Iff.rfl

theorem fullSub_le (Q : Set P) : (fullSub Q).faces ⊆ (orderComplex P).faces := fun _ h => h.1

theorem range_incl_fullSub (Q : Set P) :
    range (incl (fullSub_le Q)) =
      (Set.ofPred fun x : Pw (orderComplex P) => (x.1.support : Set P) ⊆ Q) := by
  rw [range_incl]
  ext x
  exact ⟨fun h => h.2, fun h => ⟨x.2.2.2, h⟩⟩

theorem toNerve_mem_range_iff (Q : Set P) (x : Pw (orderComplex P)) :
    toNerve x ∈ range (SSet.toTop.map (nerveSub Q).ι) ↔ (x.1.support : Set P) ⊆ Q := by
  rw [← range_enumOf x]
  constructor
  · intro h
    have := (RealizationIntersections.mem_range_toTop_ι_iff _ _).1 h _
      ⟨enumOf x, enumOf_nonDegenerate x⟩ (weightsOf x) (weightsOf_pos x) rfl
    rintro _ ⟨i, rfl⟩
    exact this i
  · intro h
    have hs : enumOf x ∈ (nerveSub Q).obj (op ⦋dimOf x⦌) := fun i => h (mem_range_self i)
    exact ⟨_, (simplex_eq_ι (A := nerveSub Q) ⟨enumOf x, hs⟩ (weightsOf x)).symm⟩

/-- `h_P` carries the full subcomplex on `Q` onto the realization of the nerve subset on `Q`. -/
theorem image_range_incl (Q : Set P) :
    homeo P '' range (incl (fullSub_le Q)) = range (SSet.toTop.map (nerveSub Q).ι) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [range_incl_fullSub] at hx
    exact (toNerve_mem_range_iff Q x).2 hx
  · intro hz
    refine ⟨fromNerve z, ?_, toNerve_fromNerve z⟩
    rw [range_incl_fullSub]
    refine (toNerve_mem_range_iff Q _).1 ?_
    rwa [toNerve_fromNerve]

/-- **The restricted homeomorphism** `P_w(K(P)|_Q) ≃ₜ |NP|_Q|` of the intrinsic realizations. -/
def homeoSub (Q : Set P) :
    Pw (fullSub Q) ≃ₜ SSet.toTop.obj ((nerveSub Q : (nerve P).Subcomplex) : SSet.{u}) :=
  (isClosedEmbedding_incl (fullSub_le Q)).isEmbedding.toHomeomorph.trans
    (((homeo P).image _).trans ((Homeomorph.setCongr (image_range_incl Q)).trans
      (RealizationIntersections.isClosedEmbedding_toTop_ι
        (nerveSub Q)).isEmbedding.toHomeomorph.symm))

/-- The restriction is given by the same formula: it commutes with the two inclusions. -/
theorem toTop_ι_homeoSub (Q : Set P) (x : Pw (fullSub Q)) :
    SSet.toTop.map (nerveSub Q).ι (homeoSub Q x) = toNerve (incl (fullSub_le Q) x) :=
  congrArg Subtype.val (Homeomorph.apply_symm_apply
    (RealizationIntersections.isClosedEmbedding_toTop_ι (nerveSub Q)).isEmbedding.toHomeomorph _)

end StableAdams.ArithmeticFractureSquare.OrderComplexNerve
