module

public import StableAdams.Topology.Homotopy.Cube.BallSimplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.ChainCoupling
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CellNormalForm
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The classical CW structure on a geometric realization

For every simplicial set `K`, the realization `SSet.toTop.obj K` (Mathlib's realization) carries a
classical CW structure in Mathlib's sense (`Topology.CWComplex (Set.univ : Set |K|)`):

* the `n`-cells are the nondegenerate `n`-simplices of `K`;
* the characteristic map of `y` is `simplex y ∘ ballSimplex n`, precomposed with the retraction
  of `ℝⁿ` onto the closed sup-norm unit ball;
* open cells are the images of interior points; they are disjoint and the characteristic maps are
  injective on them by the uniqueness of the cell normal form (`CellForm.canon_unique`);
* the inverse on an open cell is continuous because `simplex y` is a closed map (compact source,
  Hausdorff realization) and the open cell is saturated;
* the boundary of a cell lies in finitely many closed cells of lower dimension (faces of `y`);
* the weak topology comes from `CompactFactor.isClosed_iff_simplex`, reducing degenerate simplices
  to nondegenerate ones.

Consequently `|K|` has CW homotopy type in the sense of `StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType`.
-/

open CategoryTheory Opposite Simplicial Metric Set Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace RealizationCW

open RealizationPiZero CellForm CompactFactor ChainCoupling

variable {K : SSet.{u}}

/-! ### A sharpened normal form -/

lemma gDim_lt {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) (ht : ∃ j, t j = 0) : gDim t < n := by
  obtain ⟨j, hj⟩ := ht
  have hss : gSupp t ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => ?_⟩
    have : j ∈ gSupp t := h ▸ Finset.mem_univ j
    simp [gSupp, hj] at this
  have := Finset.card_lt_card hss
  rw [card_gSupp, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- `CellForm.exists_canon`, recording that the dimension of the normal form is at most the
dimension of the support of the coordinates. -/
theorem exists_canon_le {n : ℕ} (s : K _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    ∃ (k : ℕ) (y : K.nonDegenerate k) (w : stdSimplex ℝ (Fin (k + 1))) (θ : ⦋k⦌ ⟶ ⦋n⦌),
      (∀ i, 0 < w i) ∧ simplex s t = simplex y.1 w ∧ K.map θ.op s = y.1 ∧ k ≤ gDim t := by
  let e : ⦋gDim t⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk (gEnum t).toOrderHom
  have h1 : simplex s t = simplex (K.map e.op s) (gWeights t) := by
    rw [simplex_map]
    exact congrArg _ (map_gEnum_gWeights t).symm
  obtain ⟨k, π, _, y, hy⟩ := K.exists_nonDegenerate (K.map e.op s)
  have : IsSplitEpi π := isSplitEpi_of_epi π
  refine ⟨k, y, stdSimplex.map π.toOrderHom (gWeights t), section_ π ≫ e,
    map_pos_of_epi π _ (gEnum_pos t), ?_, ?_, SimplexCategory.le_of_epi π⟩
  · rw [h1, hy, simplex_map]
  · rw [op_comp, Functor.map_comp_apply, hy, ← Functor.map_comp_apply, ← op_comp,
      IsSplitEpi.id, op_id, Functor.map_id_apply]

/-! ### Open cells -/

/-- Interior points of the standard simplex. -/
def inner (n : ℕ) : Set (stdSimplex ℝ (Fin (n + 1))) := {w | ∀ i, 0 < w i}

lemma injOn_inner {n : ℕ} (y : K.nonDegenerate n) : InjOn (simplex y.1) (inner n) := by
  intro w hw w' hw' h
  obtain ⟨-, -, h⟩ := canon_unique y y w w' hw hw' h
  exact eq_of_heq h

lemma preimage_image_inner {n : ℕ} (y : K.nonDegenerate n) :
    simplex y.1 ⁻¹' (simplex y.1 '' inner n) = inner n := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro w ⟨w', hw', he⟩
  by_contra hw
  obtain ⟨k, y'', w'', -, hpos, heq, -, hk⟩ := exists_canon_le y.1 w
  have h0 : ∃ j, w j = 0 := by
    simp only [inner, mem_ofPred_eq, not_forall, not_lt] at hw
    obtain ⟨j, hj⟩ := hw
    exact ⟨j, le_antisymm hj (w.2.1 j)⟩
  have hlt := gDim_lt w h0
  obtain ⟨hkn, -, -⟩ := canon_unique y'' y w'' w' hpos hw' (heq.symm.trans he.symm)
  omega

/-- The realization of a nondegenerate simplex restricts to a homeomorphism from the interior
points onto the open cell. -/
noncomputable def openCellHomeo {n : ℕ} (y : K.nonDegenerate n) :
    (simplex y.1 ⁻¹' (simplex y.1 '' inner n)) ≃ₜ (simplex y.1 '' inner n) :=
  (Equiv.ofBijective ((simplex y.1 '' inner n).restrictPreimage (simplex y.1))
    ⟨fun a b h => by
      have hab := congrArg Subtype.val h
      have ha := (preimage_image_inner y).subset a.2
      have hb := (preimage_image_inner y).subset b.2
      exact Subtype.ext (injOn_inner y ha hb hab),
     fun ⟨z, w, hw, hz⟩ => ⟨⟨w, subset_preimage_image _ _ hw⟩, Subtype.ext hz⟩⟩).toHomeomorphOfContinuousClosed
    (simplex y.1).continuous.restrictPreimage
    ((simplex y.1).continuous.isClosedMap.restrictPreimage _)

lemma openCellHomeo_apply {n : ℕ} (y : K.nonDegenerate n)
    (a : simplex y.1 ⁻¹' (simplex y.1 '' inner n)) :
    ((openCellHomeo y a : simplex y.1 '' inner n) : |K|) = simplex y.1 a.1 := rfl

lemma openCellHomeo_symm_mem {n : ℕ} (y : K.nonDegenerate n) (z : simplex y.1 '' inner n) :
    ((openCellHomeo y).symm z).1 ∈ inner n := by
  exact (preimage_image_inner y).subset ((openCellHomeo y).symm z).2

/-! ### Characteristic maps -/

/-- The characteristic map on all of `ℝⁿ` (the retraction onto the closed ball first). -/
noncomputable def chi {n : ℕ} (y : K _⦋n⦌) (x : Fin n → ℝ) : |K| :=
  simplex y (ballSimplex n (clamp n x))

lemma continuous_chi {n : ℕ} (y : K _⦋n⦌) : Continuous (chi y) :=
  (simplex y).continuous.comp ((ballSimplex n).continuous.comp (continuous_clamp n))

lemma chi_of_mem {n : ℕ} (y : K _⦋n⦌) {x : Fin n → ℝ} (hx : x ∈ closedBall (0 : Fin n → ℝ) 1) :
    chi y x = simplex y (ballSimplex n ⟨x, hx⟩) := by
  rw [chi, clamp_of_mem n hx]

lemma chi_symm {n : ℕ} (y : K _⦋n⦌) (w : stdSimplex ℝ (Fin (n + 1))) :
    chi y ((ballSimplex n).symm w) = simplex y w := by
  rw [chi_of_mem y ((ballSimplex n).symm w).2]
  simp

lemma chi_image_closedBall {n : ℕ} (y : K _⦋n⦌) :
    chi y '' closedBall (0 : Fin n → ℝ) 1 = range (simplex y) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (chi_of_mem y hx).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, ((ballSimplex n).symm w).2, chi_symm y w⟩

lemma chi_image_ball {n : ℕ} (y : K _⦋n⦌) :
    chi y '' ball (0 : Fin n → ℝ) 1 = simplex y '' inner n := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := ball_subset_closedBall hx
    refine ⟨_, ?_, (chi_of_mem y hx').symm⟩
    exact (ballSimplex_pos_iff n ⟨x, hx'⟩).2 hx
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ballSimplex_symm_mem_ball n w hw, chi_symm y w⟩

open scoped Classical in
/-- The characteristic map of a nondegenerate simplex, as a partial equivalence from the open
sup-norm unit ball onto the open cell. -/
noncomputable def charMap {n : ℕ} (y : K.nonDegenerate n) : PartialEquiv (Fin n → ℝ) |K| where
  toFun := chi y.1
  invFun z := if hz : z ∈ simplex y.1 '' inner n then
    ((ballSimplex n).symm ((openCellHomeo y).symm ⟨z, hz⟩).1 : Fin n → ℝ) else 0
  source := ball 0 1
  target := simplex y.1 '' inner n
  map_source' x hx := by
    rw [← chi_image_ball]
    exact mem_image_of_mem _ hx
  map_target' z hz := by
    rw [dite_eq_left_of_eq_true (eq_true hz)]
    exact ballSimplex_symm_mem_ball n _ (openCellHomeo_symm_mem y _)
  left_inv' x hx := by
    have hx' := ball_subset_closedBall hx
    have hm : chi y.1 x ∈ simplex y.1 '' inner n := by
      rw [← chi_image_ball]; exact mem_image_of_mem _ hx
    rw [dite_eq_left_of_eq_true (eq_true hm)]
    have hpre : ballSimplex n ⟨x, hx'⟩ ∈ simplex y.1 ⁻¹' (simplex y.1 '' inner n) := by
      rw [mem_preimage, ← chi_of_mem y.1 hx']; exact hm
    have : (openCellHomeo y).symm ⟨chi y.1 x, hm⟩ = ⟨_, hpre⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (chi_of_mem y.1 hx')
    rw [this]
    simp
  right_inv' z hz := by
    rw [dite_eq_left_of_eq_true (eq_true hz)]
    rw [chi_symm]
    exact congrArg Subtype.val ((openCellHomeo y).apply_symm_apply ⟨z, hz⟩)

lemma charMap_apply {n : ℕ} (y : K.nonDegenerate n) : ⇑(charMap y) = chi y.1 := rfl

lemma continuousOn_charMap_symm {n : ℕ} (y : K.nonDegenerate n) :
    ContinuousOn (charMap y).symm (charMap y).target := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (charMap y).target.domRestrict (charMap y).symm = fun z =>
      ((ballSimplex n).symm ((openCellHomeo y).symm z).1 : Fin n → ℝ) := by
    funext z
    simp only [domRestrict_apply]
    exact dite_eq_left_of_eq_true (eq_true z.2)
  rw [this]
  exact continuous_subtype_val.comp ((ballSimplex n).symm.continuous.comp
    (continuous_subtype_val.comp (openCellHomeo y).symm.continuous))

/-! ### Closure-finiteness -/

/-- The nondegenerate `m`-simplices that are faces of `y`. -/
def faceSet {n : ℕ} (y : K _⦋n⦌) (m : ℕ) : Set (K.nonDegenerate m) :=
  Subtype.val ⁻¹' range (fun θ : ⦋m⦌ ⟶ ⦋n⦌ => K.map θ.op y)

lemma finite_faceSet {n : ℕ} (y : K _⦋n⦌) (m : ℕ) : (faceSet y m).Finite :=
  (finite_range _).preimage Subtype.val_injective.injOn

lemma mapsTo_sphere {n : ℕ} (y : K.nonDegenerate n) :
    MapsTo (chi y.1) (Metric.sphere 0 1) (⋃ (m < n) (j ∈ (finite_faceSet y.1 m).toFinset),
      charMap j '' closedBall 0 1) := by
  intro x hx
  have hx' := sphere_subset_closedBall hx
  have hnb : x ∉ ball (0 : Fin n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm] at hx
    rw [mem_ball_zero_iff, hx]
    exact lt_irrefl _
  set w := ballSimplex n ⟨x, hx'⟩
  have h0 : ∃ j, w j = 0 := by
    change (⟨x, hx'⟩ : closedBall (0 : Fin n → ℝ) 1).1 ∉ ball (0 : Fin n → ℝ) 1 at hnb
    rw [← ballSimplex_pos_iff] at hnb
    simp only [not_forall, not_lt] at hnb
    obtain ⟨j, hj⟩ := hnb
    exact ⟨j, le_antisymm hj (w.2.1 j)⟩
  obtain ⟨k, y'', w'', θ, -, heq, hθ, hk⟩ := exists_canon_le y.1 w
  have hkn : k < n := lt_of_le_of_lt hk (gDim_lt w h0)
  simp only [mem_iUnion]
  refine ⟨k, hkn, y'', (Set.Finite.mem_toFinset _).2 ⟨θ, hθ⟩, ?_⟩
  rw [charMap_apply, chi_image_closedBall, chi_of_mem y.1 hx', heq]
  exact mem_range_self _

/-! ### The CW structure -/

/-- **The classical CW structure on a geometric realization.** -/
noncomputable instance instCWComplex (K : SSet.{u}) :
    Topology.CWComplex (Set.univ : Set (SSet.toTop.obj K)) where
  cell n := K.nonDegenerate n
  map n y := charMap y
  source_eq n y := rfl
  continuousOn n y := (continuous_chi y.1).continuousOn
  continuousOn_symm n y := continuousOn_charMap_symm y
  pairwiseDisjoint' := by
    rintro ⟨n, y⟩ - ⟨m, y'⟩ - hne
    simp only [Function.onFun]
    change Disjoint (chi y.1 '' _) (chi y'.1 '' _)
    rw [chi_image_ball, chi_image_ball, Set.disjoint_left]
    rintro z ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
    obtain ⟨rfl, hy, -⟩ := canon_unique y y' w w' hw hw' he.symm
    exact hne (Sigma.ext rfl hy)
  mapsTo' n y := ⟨fun m => (finite_faceSet y.1 m).toFinset, mapsTo_sphere y⟩
  closed' A _ hA := by
    rw [isClosed_iff_simplex]
    intro n s
    obtain ⟨m, f, _, y, rfl⟩ := K.exists_nonDegenerate s
    have hy : IsClosed (simplex y.1 ⁻¹' A) := by
      have := (hA m y).preimage (simplex y.1).continuous
      change IsClosed (simplex y.1 ⁻¹' (A ∩ chi y.1 '' closedBall 0 1)) at this
      rwa [chi_image_closedBall, preimage_inter, preimage_range, inter_univ] at this
    have he : simplex (K.map f.op y.1) ⁻¹' A =
        stdSimplex.map f.toOrderHom ⁻¹' (simplex y.1 ⁻¹' A) := by
      ext t
      simp only [mem_preimage, simplex_map]
    rw [he]
    exact hy.preimage (stdSimplex.continuous_map _)
  union' := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨k, y, w, -, rfl⟩ := exists_canon_point z
    simp only [mem_iUnion]
    refine ⟨k, y, ?_⟩
    change _ ∈ chi y.1 '' _
    rw [chi_image_closedBall]
    exact mem_range_self _

/-- **Realizations have CW homotopy type**, in the exact form of the body of
`StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType (SSet.toTop.obj K)`. -/
theorem hasCWType (K : SSet.{u}) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : T2Space Z) (C : Set Z) (_ : CWComplex C),
      Nonempty (ContinuousMap.HomotopyEquiv (SSet.toTop.obj K) C) :=
  ⟨SSet.toTop.obj K, inferInstance, inferInstance, Set.univ, instCWComplex K,
    ⟨(Homeomorph.Set.univ (SSet.toTop.obj K)).symm.toHomotopyEquiv⟩⟩

end RealizationCW

end StableAdams.GammaSpaceHomotopyTheory
