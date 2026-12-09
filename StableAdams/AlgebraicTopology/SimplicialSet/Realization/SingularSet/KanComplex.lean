module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Order.Lattice
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel

@[expose] public section

/-!
# Every singular complex is Kan

For a topological space `Y`, the singular simplicial set
`TopCat.toSSet.obj Y` is a Kan complex. A compatible family of singular faces on the horn
`Λ[n + 1, i]` is glued along the finite closed cover of the topological horn by its faces, and
precomposed with an explicit continuous retraction of `Δ^{n+1}` onto the topological horn.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace StableAdams.GammaSpaceHomotopyTheory.SingularKan

variable {n : ℕ}

section
variable {m : ℕ}

/-- The barycentric coordinates of a point of the face `y j = 0`, viewed in `Δ^n`. -/
noncomputable def faceRestrict (j : Fin (m + 1)) (y : stdSimplex ℝ (Fin (m + 1)))
    (hy : y j = 0) : stdSimplex ℝ (Fin m) :=
  ⟨fun a ↦ y (j.succAbove a), fun a ↦ stdSimplex.zero_le y _, by
    have h := stdSimplex.sum_eq_one y
    rw [Fin.sum_univ_succAbove _ j, hy, zero_add] at h
    exact h⟩

@[simp]
lemma faceRestrict_apply (j : Fin (m + 1)) (y : stdSimplex ℝ (Fin (m + 1))) (hy : y j = 0)
    (a : Fin m) : faceRestrict j y hy a = y (j.succAbove a) := rfl

lemma map_apply_succAbove (j : Fin (m + 1)) (z : stdSimplex ℝ (Fin m)) (a : Fin m) :
    stdSimplex.map j.succAbove z (j.succAbove a) = z a := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have : (Finset.univ.filter fun b : Fin m ↦ j.succAbove b = j.succAbove a) = {a} := by
    ext b
    simp
  rw [this, Finset.sum_singleton]

lemma map_apply_self (j : Fin (m + 1)) (z : stdSimplex ℝ (Fin m)) :
    stdSimplex.map j.succAbove z j = 0 := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have : (Finset.univ.filter fun b : Fin m ↦ j.succAbove b = j) = ∅ := by
    ext b
    simp [Fin.succAbove_ne]
  rw [this, Finset.sum_empty]

lemma map_faceRestrict (j : Fin (m + 1)) (y : stdSimplex ℝ (Fin (m + 1))) (hy : y j = 0) :
    stdSimplex.map j.succAbove (faceRestrict j y hy) = y := by
  ext b
  by_cases hb : b = j
  · subst hb
    rw [map_apply_self, hy]
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hb
    rw [map_apply_succAbove, faceRestrict_apply]

lemma faceRestrict_map (j : Fin (m + 1)) (z : stdSimplex ℝ (Fin m))
    (h : stdSimplex.map j.succAbove z j = 0) :
    faceRestrict j (stdSimplex.map j.succAbove z) h = z := by
  ext a
  exact map_apply_succAbove j z a

lemma faceRestrict_congr (j : Fin (m + 1)) {y y' : stdSimplex ℝ (Fin (m + 1))} (e : y = y')
    (hy : y j = 0) (hy' : y' j = 0) : faceRestrict j y hy = faceRestrict j y' hy' := by
  subst e; rfl

end

lemma succAbove_comp_succAbove {j k : Fin (n + 2)} (hjk : j < k) :
    k.succAbove ∘ (j.castPred (Fin.ne_last_of_lt hjk)).succAbove =
      j.succAbove ∘ (k.pred (Fin.ne_zero_of_lt hjk)).succAbove := by
  funext a
  simp only [Function.comp_apply]
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_pred]
  rw [Fin.lt_def] at hjk
  split_ifs <;> simp_all <;> omega

/-- The compatibility condition on a family of maps out of the faces of `Δ^{n+1}`
(other than the `i`-th), expressed on points of `Δ^{n-1}` (here `stdSimplex ℝ (Fin n)`). -/
def FaceCompatible {Z : Type*} (i : Fin (n + 2))
    (g : ∀ j : Fin (n + 2), j ≠ i → stdSimplex ℝ (Fin (n + 1)) → Z) : Prop :=
  ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k) (z : stdSimplex ℝ (Fin n)),
    g j hj (stdSimplex.map (k.pred (Fin.ne_zero_of_lt hjk)).succAbove z) =
      g k hk (stdSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove z)

lemma FaceCompatible.eq_of_lt {Z : Type*} {i : Fin (n + 2)}
    {g : ∀ j : Fin (n + 2), j ≠ i → stdSimplex ℝ (Fin (n + 1)) → Z} (hg : FaceCompatible i g)
    (y : stdSimplex ℝ (Fin (n + 2))) {j k : Fin (n + 2)} (hj : j ≠ i) (hk : k ≠ i)
    (hjk : j < k) (hyj : y j = 0) (hyk : y k = 0) :
    g j hj (faceRestrict j y hyj) = g k hk (faceRestrict k y hyk) := by
  set w := faceRestrict j y hyj
  have hw : w (k.pred (Fin.ne_zero_of_lt hjk)) = 0 := by
    simp only [w, faceRestrict_apply, Fin.succAbove_pred_of_lt _ _ hjk, hyk]
  set z := faceRestrict _ w hw
  have h1 : w = stdSimplex.map (k.pred (Fin.ne_zero_of_lt hjk)).succAbove z :=
    (map_faceRestrict _ w hw).symm
  have h2 : stdSimplex.map k.succAbove
      (stdSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove z) = y := by
    rw [stdSimplex.map_comp_apply, succAbove_comp_succAbove hjk, ← stdSimplex.map_comp_apply,
      ← h1, map_faceRestrict]
  rw [h1, hg j k hj hk hjk z]
  congr 1
  rw [← faceRestrict_map k (stdSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove z)
    (map_apply_self _ _)]
  exact faceRestrict_congr k h2 _ _

lemma FaceCompatible.eq {Z : Type*} {i : Fin (n + 2)}
    {g : ∀ j : Fin (n + 2), j ≠ i → stdSimplex ℝ (Fin (n + 1)) → Z} (hg : FaceCompatible i g)
    (y : stdSimplex ℝ (Fin (n + 2))) {j k : Fin (n + 2)} (hj : j ≠ i) (hk : k ≠ i)
    (hyj : y j = 0) (hyk : y k = 0) :
    g j hj (faceRestrict j y hyj) = g k hk (faceRestrict k y hyk) := by
  rcases lt_trichotomy j k with h | rfl | h
  · exact hg.eq_of_lt y hj hk h hyj hyk
  · rfl
  · exact (hg.eq_of_lt y hk hj h hyk hyj).symm

lemma nonempty_erase (i : Fin (n + 2)) : (Finset.univ.erase i).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨j, by simpa using hj⟩

/-- The minimum of the coordinates of `x` other than the `i`-th. -/
noncomputable def minCoord (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 2))) : ℝ :=
  (Finset.univ.erase i).inf' (nonempty_erase i) fun j ↦ x j

lemma continuous_minCoord (i : Fin (n + 2)) : Continuous (minCoord i) :=
  Continuous.finset_inf'_apply (nonempty_erase i) fun j _ ↦
    (continuous_apply j).comp continuous_subtype_val

lemma minCoord_nonneg (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 2))) :
    0 ≤ minCoord i x :=
  (Finset.le_inf'_iff _ _).2 fun j _ ↦ stdSimplex.zero_le x j

lemma minCoord_le (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 2))) {j : Fin (n + 2)}
    (hj : j ≠ i) : minCoord i x ≤ x j :=
  Finset.inf'_le _ (by simpa using hj)

lemma minCoord_eq_zero (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 2))) {j : Fin (n + 2)}
    (hj : j ≠ i) (h : x j = 0) : minCoord i x = 0 :=
  le_antisymm (h ▸ minCoord_le i x hj) (minCoord_nonneg i x)

/-- The retraction of `Δ^{n+1}` onto the horn `⋃_{j ≠ i} {y j = 0}`: subtract the minimum of
the coordinates other than the `i`-th from each of them and add the excess to coordinate `i`. -/
noncomputable def hornRetraction (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 2))) :
    stdSimplex ℝ (Fin (n + 2)) :=
  ⟨fun j ↦ if j = i then x j + (n + 1) * minCoord i x else x j - minCoord i x, by
    constructor
    · intro j
      dsimp only
      split_ifs with h
      · have := stdSimplex.zero_le x j
        have := minCoord_nonneg i x
        positivity
      · exact sub_nonneg.2 (minCoord_le i x h)
    · have h := stdSimplex.sum_eq_one x
      rw [Fin.sum_univ_succAbove _ i] at h ⊢
      simp only [Fin.succAbove_ne, ite_false, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith⟩

lemma hornRetraction_apply_of_ne (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 2)))
    {j : Fin (n + 2)} (hj : j ≠ i) : hornRetraction i x j = x j - minCoord i x :=
  ite_eq_right_iff.2 fun h ↦ absurd h hj

lemma continuous_hornRetraction (i : Fin (n + 2)) : Continuous (hornRetraction i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  have hx : Continuous fun x : stdSimplex ℝ (Fin (n + 2)) ↦ x j :=
    (continuous_apply j).comp continuous_subtype_val
  by_cases h : j = i
  · simp only [h, ite_true]
    exact (h ▸ hx).add (continuous_const.mul (continuous_minCoord i))
  · simp only [h, ite_false]
    exact hx.sub (continuous_minCoord i)

lemma exists_hornRetraction_eq_zero (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 2))) :
    ∃ j, ∃ _ : j ≠ i, hornRetraction i x j = 0 := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf' (nonempty_erase i) fun j ↦ x j
  have hj' : j ≠ i := by simpa using hj
  exact ⟨j, hj', by rw [hornRetraction_apply_of_ne i x hj', minCoord, ← h, sub_self]⟩

lemma hornRetraction_eq_self (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 2)))
    {j : Fin (n + 2)} (hj : j ≠ i) (h : x j = 0) : hornRetraction i x = x := by
  ext l
  have h0 := minCoord_eq_zero i x hj h
  change (if l = i then _ else _) = _
  split_ifs <;> simp [h0]

/-- The filler: glue the faces along the horn and precompose with `hornRetraction`. -/
noncomputable def hornFiller {Z : Type*} (i : Fin (n + 2))
    (g : ∀ j : Fin (n + 2), j ≠ i → stdSimplex ℝ (Fin (n + 1)) → Z)
    (x : stdSimplex ℝ (Fin (n + 2))) : Z :=
  g (exists_hornRetraction_eq_zero i x).choose
    (exists_hornRetraction_eq_zero i x).choose_spec.choose
    (faceRestrict _ (hornRetraction i x)
      (exists_hornRetraction_eq_zero i x).choose_spec.choose_spec)

lemma hornFiller_eq {Z : Type*} {i : Fin (n + 2)}
    {g : ∀ j : Fin (n + 2), j ≠ i → stdSimplex ℝ (Fin (n + 1)) → Z} (hg : FaceCompatible i g)
    (x : stdSimplex ℝ (Fin (n + 2))) {j : Fin (n + 2)} (hj : j ≠ i)
    (h : hornRetraction i x j = 0) :
    hornFiller i g x = g j hj (faceRestrict j (hornRetraction i x) h) :=
  hg.eq _ _ _ _ _

lemma hornFiller_map_succAbove {Z : Type*} {i : Fin (n + 2)}
    {g : ∀ j : Fin (n + 2), j ≠ i → stdSimplex ℝ (Fin (n + 1)) → Z} (hg : FaceCompatible i g)
    {j : Fin (n + 2)} (hj : j ≠ i) (z : stdSimplex ℝ (Fin (n + 1))) :
    hornFiller i g (stdSimplex.map j.succAbove z) = g j hj z := by
  have h0 := map_apply_self j z
  have e := hornRetraction_eq_self i _ hj h0
  rw [hornFiller_eq hg _ hj (by rw [e, h0]), faceRestrict_congr j e _ h0, faceRestrict_map]

lemma continuous_hornFiller {Z : Type*} [TopologicalSpace Z] {i : Fin (n + 2)}
    {g : ∀ j : Fin (n + 2), j ≠ i → stdSimplex ℝ (Fin (n + 1)) → Z} (hg : FaceCompatible i g)
    (hgc : ∀ j hj, Continuous (g j hj)) : Continuous (hornFiller i g) := by
  let F : {j : Fin (n + 2) // j ≠ i} → Set (stdSimplex ℝ (Fin (n + 2))) :=
    fun j ↦ {x | hornRetraction i x j.1 = 0}
  have hc : ∀ b : Fin (n + 2), Continuous fun x ↦ hornRetraction i x b :=
    fun b ↦ (continuous_apply b).comp (continuous_subtype_val.comp
      (continuous_hornRetraction i))
  refine LocallyFinite.continuous (f := F) (locallyFinite_of_finite F) ?_
    (fun j ↦ isClosed_eq (hc j.1) continuous_const) ?_
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨j, hj, h⟩ := exists_hornRetraction_eq_zero i x
    exact Set.mem_iUnion.2 ⟨⟨j, hj⟩, h⟩
  · rintro ⟨j, hj⟩
    rw [continuousOn_iff_continuous_domRestrict]
    have : (F ⟨j, hj⟩).domRestrict (hornFiller i g) =
        fun x ↦ g j hj (faceRestrict j (hornRetraction i x.1) x.2) := by
      funext x
      exact hornFiller_eq hg x.1 hj x.2
    rw [this]
    exact (hgc j hj).comp (Continuous.subtype_mk (continuous_pi fun a ↦
      (hc (j.succAbove a)).comp continuous_subtype_val) _)

end StableAdams.GammaSpaceHomotopyTheory.SingularKan

namespace StableAdams.GammaSpaceHomotopyTheory

open SingularKan

/-- Every singular simplicial set is a Kan complex. -/
instance singularComplex_kanComplex (Y : TopCat.{u}) :
    SSet.KanComplex (TopCat.toSSet.obj Y) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  let g : ∀ j : Fin (n + 2), j ≠ i → C(stdSimplex ℝ (Fin (n + 1)), Y) :=
    fun j hj ↦ Y.toSSetObjEquivSet _ (SSet.yonedaEquiv (f j hj))
  have hg : FaceCompatible i (fun j hj ↦ g j hj) := by
    intro j k hj hk hjk z
    cases n with
    | zero =>
      have := stdSimplex.sum_eq_one z
      simp at this
    | succ m =>
      have h := congrArg (fun φ ↦ Y.toSSetObjEquivSet _ (SSet.yonedaEquiv φ) z)
        (hf.δ_pred_comp j k hj hk hjk)
      simpa [g, SSet.stdSimplex.yonedaEquiv_δ_comp] using h
  refine ⟨SSet.yonedaEquiv.symm ((Y.toSSetObjEquivSet _).symm
    ⟨hornFiller i (fun j hj ↦ g j hj),
      continuous_hornFiller hg fun j hj ↦ (g j hj).continuous⟩), fun j hj ↦ ?_⟩
  apply SSet.yonedaEquiv.injective
  apply (Y.toSSetObjEquivSet _).injective
  ext z
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, TopCat.toSSetObjEquivSet_δ_apply]
  simpa [g] using hornFiller_map_succAbove hg hj z

end StableAdams.GammaSpaceHomotopyTheory
