module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Coend.NormalForm
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.IntervalCone
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The attaching data of the skeletal filtration (`proper-simplicial-skeletal-coend`, part 1)

For a simplicial space `Z` and `n : ℕ`:

* `truncMap : Q_N → Q_{N'}` (`N ≤ N'`), compatible with composition (`truncMap_trans`,
  `truncMap_refl`);
* `attachSet n = P_n(Z) = (Lₙ Z × Δⁿ) ∪ (Zₙ × ∂Δⁿ) ⊂ Zₙ × Δⁿ`, with `Lₙ Z` the actual closed union of
  degeneracy images (`degenUnion`), a closed subspace (`isClosed_attachSet`) for simplicial CGWH `Z`;
* `phi n : P_n(Z) → Q_{n-1}(Z)`, the attaching map. On a degeneracy piece `z = Z(α) y` it is
  `[y, α_* t]` (`phi_degen`), on a face piece `t = δᵢ_* u` it is `[Z(δᵢ) z, u]` (`phi_face`); in
  general it is the class of the normal form (`phi_eq`). It is continuous by finite closed pasting
  over these pieces (`continuous_phiFun`), using the closed degeneracy embeddings of a simplicial
  CGWH space.
-/

noncomputable section

open CategoryTheory Limits Opposite Topology Simplicial StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}}

theorem continuous_mkT (N : ℤ) (n : SimplexCategory) (hn : (n.len : ℤ) ≤ N) :
    Continuous fun p : Z.obj (op n) × Δ.{u} n => mkT N n hn p.1 p.2 :=
  continuous_quot_mk.comp ((continuous_sigmaMk
    (i := (⟨n, hn⟩ : {n : SimplexCategory // (n.len : ℤ) ≤ N}))).comp
      (continuous_fst.prodMk continuous_snd))

variable (Z) in
/-- The inclusion `Q_N → Q_{N'}`. -/
def truncMap {N N' : ℤ} (h : N ≤ N') : C(QT Z N, QT Z N') where
  toFun := Quot.lift (fun g : GenT Z N => mkT N' g.1.1 (le_trans g.1.2 h) g.2.1 g.2.2)
    fun _ _ r => by
      cases r with
      | mk α z t => exact mkT_rel N' _ _ α z t
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun k =>
    continuous_mkT N' k.1 (le_trans k.2 h))

theorem truncMap_mkT {N N' : ℤ} (h : N ≤ N') (n : SimplexCategory) (hn : (n.len : ℤ) ≤ N)
    (z : Z.obj (op n)) (t : Δ.{u} n) :
    truncMap Z h (mkT N n hn z t) = mkT N' n (le_trans hn h) z t := rfl

theorem truncToQ_truncMap {N N' : ℤ} (h : N ≤ N') (x : QT Z N) :
    truncToQ Z N' (truncMap Z h x) = truncToQ Z N x := by
  obtain ⟨n, hn, z, t, rfl⟩ := mkT_surjective N x
  rfl

theorem truncMap_trans {N N' N'' : ℤ} (h : N ≤ N') (h' : N' ≤ N'') (x : QT Z N) :
    truncMap Z h' (truncMap Z h x) = truncMap Z (h.trans h') x := by
  obtain ⟨n, hn, z, t, rfl⟩ := mkT_surjective N x
  rfl

theorem truncMap_refl {N : ℤ} (x : QT Z N) : truncMap Z le_rfl x = x := by
  obtain ⟨n, hn, z, t, rfl⟩ := mkT_surjective N x
  rfl

/-! ### The attaching subspace -/

variable (Z) in
/-- **`P_n(Z) = (Lₙ Z × Δⁿ) ∪ (Zₙ × ∂Δⁿ) ⊂ Zₙ × Δⁿ`.** -/
def attachSet (n : ℕ) : Set (Z.obj (op (SimplexCategory.mk n)) × Δ.{u} (SimplexCategory.mk n)) :=
  StableAdams.ArithmeticFractureSquare.NDR.coordUnion (degenUnion Z n) (bdry (SimplexCategory.mk n))

theorem mem_attachSet {n : ℕ} {p : Z.obj (op (SimplexCategory.mk n)) × Δ.{u} (SimplexCategory.mk n)} :
    p ∈ attachSet Z n ↔ p.1 ∈ degenUnion Z n ∨ p.2 ∈ bdry (SimplexCategory.mk n) := by
  simp [attachSet, StableAdams.ArithmeticFractureSquare.NDR.coordUnion]

theorem isClosed_attachSet (hZ : IsCGWHSimplicial Z) (n : ℕ) : IsClosed (attachSet Z n) :=
  ((isClosed_degenUnion n hZ).prod isClosed_univ).union (isClosed_univ.prod (isClosed_bdry _))

theorem nf_lt_attach {n : ℕ} {p : Z.obj (op (SimplexCategory.mk n)) × Δ.{u} (SimplexCategory.mk n)}
    (hp : p ∈ attachSet Z n) : (nf ⟨SimplexCategory.mk n, p.1, p.2⟩).1 < n := by
  rcases mem_attachSet.1 hp with h | h
  · exact nf_lt_of_degen h p.2
  · exact nf_lt_of_bdry p.1 h

/-- The attaching map on points. -/
def phiFun (n : ℕ) (p : attachSet Z n) : QT Z ((n : ℤ) - 1) :=
  mkT _ (SimplexCategory.mk (nf ⟨SimplexCategory.mk n, p.1.1, p.1.2⟩).1)
    (by have := nf_lt_attach p.2; simp only [SimplexCategory.len_mk]; omega)
    (nf ⟨SimplexCategory.mk n, p.1.1, p.1.2⟩).2.1 (nf ⟨SimplexCategory.mk n, p.1.1, p.1.2⟩).2.2

/-- **The attaching map is the class of any equivalent generator of lower degree.** -/
theorem phi_eq {n : ℕ} (p : attachSet Z n) (k : SimplexCategory) (hk : (k.len : ℤ) ≤ (n : ℤ) - 1)
    (z : Z.obj (op k)) (t : Δ.{u} k)
    (h : nf ⟨SimplexCategory.mk n, p.1.1, p.1.2⟩ = nf ⟨k, z, t⟩) :
    phiFun n p = mkT _ k hk z t := by
  rw [mkT_of_isNF _ hk (nf_spec ⟨k, z, t⟩)]
  exact mkT_congr_sigma _ h _ _

/-- A section of a latching index. -/
def latchSec {n : ℕ} (α : LatchIdx n) : SimplexCategory.mk α.k ⟶ SimplexCategory.mk n :=
  haveI := α.epi
  haveI : IsSplitEpi α.hom := isSplitEpi_of_epi α.hom
  section_ α.hom

theorem latchSec_comp {n : ℕ} (α : LatchIdx n) : latchSec α ≫ α.hom = 𝟙 _ := by
  haveI := α.epi
  haveI : IsSplitEpi α.hom := isSplitEpi_of_epi α.hom
  exact IsSplitEpi.id α.hom

theorem latchSec_map {n : ℕ} (α : LatchIdx n) (y : Z.obj (op (SimplexCategory.mk α.k))) :
    Z.map (latchSec α).op (Z.map α.hom.op y) = y := by
  change (Z.map α.hom.op ≫ Z.map (latchSec α).op) y = y
  rw [← Z.map_comp, ← op_comp, latchSec_comp, op_id, Z.map_id]
  rfl

/-- The attaching map on a degeneracy piece. -/
theorem phi_degen {n : ℕ} (p : attachSet Z n) (α : LatchIdx n)
    (hp : p.1.1 ∈ Set.range (Z.map α.hom.op)) :
    phiFun n p = mkT _ (SimplexCategory.mk α.k) (by have := α.lt; simp; omega)
      (Z.map (latchSec α).op p.1.1) (simplexMap α.hom p.1.2) := by
  obtain ⟨y, hy⟩ := hp
  refine phi_eq p _ _ _ _ ?_
  rw [← hy, latchSec_map]
  exact nf_rel' α.hom y p.1.2

/-- Deleting the vanishing coordinate `i` of a boundary point. -/
def dropFace {n : ℕ} (i : Fin (n + 2)) (t : {t : Δ.{u} (SimplexCategory.mk (n + 1)) // coord t i = 0}) :
    Δ.{u} (SimplexCategory.mk n) :=
  (SimplexCategory.toTopSet _).symm ⟨fun j => coord t.1 (i.succAbove j), fun j => coord_nonneg _ _, by
    have h := sum_coord t.1
    rw [Fin.sum_univ_succAbove _ i, t.2, zero_add] at h
    exact h⟩

theorem coord_dropFace {n : ℕ} (i : Fin (n + 2))
    (t : {t : Δ.{u} (SimplexCategory.mk (n + 1)) // coord t i = 0}) (j : Fin (n + 1)) :
    coord (dropFace i t) j = coord t.1 (i.succAbove j) := rfl

theorem continuous_dropFace {n : ℕ} (i : Fin (n + 2)) :
    Continuous (dropFace.{u} (n := n) i) := by
  refine (SimplexCategory.toTopSet _).symm.continuous.comp
    (Continuous.subtype_mk (continuous_pi fun j => ?_) _)
  exact (continuous_coord _).comp continuous_subtype_val

theorem simplexMap_dropFace {n : ℕ} (i : Fin (n + 2))
    (t : {t : Δ.{u} (SimplexCategory.mk (n + 1)) // coord t i = 0}) :
    simplexMap (SimplexCategory.δ i) (dropFace i t) = t.1 := by
  apply Δ_ext
  intro j
  rw [coord_simplexMap]
  by_cases hj : j = i
  · subst hj
    rw [Finset.sum_eq_zero, t.2]
    intro k hk
    exact absurd (Finset.mem_filter.1 hk).2 (Fin.succAbove_ne j k)
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    refine (Finset.sum_eq_single_of_mem (f := fun x => coord (dropFace i t) x)
      (s := Finset.univ.filter fun x => (SimplexCategory.δ i) x = i.succAbove k) k
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      fun k' hk' hkk => ?_).trans rfl
    exact absurd (Fin.succAbove_right_injective (p := i) (Finset.mem_filter.1 hk').2) hkk

/-- The attaching map on a face piece. -/
theorem phi_face {n : ℕ} (p : attachSet Z (n + 1)) (i : Fin (n + 2)) (hp : coord p.1.2 i = 0) :
    phiFun (n + 1) p = mkT _ (SimplexCategory.mk n) (by simp)
      (Z.map (SimplexCategory.δ i).op p.1.1) (dropFace i ⟨p.1.2, hp⟩) := by
  refine phi_eq p _ _ _ _ ?_
  have := nf_rel' (Z := Z) (SimplexCategory.δ i) p.1.1 (dropFace i ⟨p.1.2, hp⟩)
  rw [simplexMap_dropFace] at this
  exact this.symm

/-- **The attaching map is continuous**, for a simplicial CGWH space. -/
theorem continuous_phiFun (hZ : IsCGWHSimplicial Z) (n : ℕ) : Continuous (phiFun (Z := Z) n) := by
  cases n with
  | zero =>
    haveI : IsEmpty (attachSet Z 0) := ⟨fun p => by
      rcases mem_attachSet.1 p.2 with h | h
      · rw [degenUnion_zero] at h; exact h
      · rw [bdry_zero] at h; exact h⟩
    exact continuous_of_const fun x => isEmptyElim x
  | succ n =>
    let S : LatchIdx (n + 1) ⊕ Fin (n + 2) → Set (attachSet Z (n + 1)) := fun c =>
      match c with
      | .inl α => {p | p.1.1 ∈ Set.range (Z.map α.hom.op)}
      | .inr i => {p | coord p.1.2 i = 0}
    refine LocallyFinite.continuous (f := S) (locallyFinite_of_finite _) ?_ ?_ ?_
    · refine Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 ?_
      rcases mem_attachSet.1 p.2 with h | ⟨i, hi⟩
      · obtain ⟨α, hα⟩ := Set.mem_iUnion.1 h
        exact ⟨.inl α, hα⟩
      · exact ⟨.inr i, hi⟩
    · rintro (α | i)
      · exact ((isClosedEmbedding_degen _ hZ α).isClosed_range).preimage
          (continuous_fst.comp continuous_subtype_val)
      · exact isClosed_eq ((continuous_coord i).comp (continuous_snd.comp continuous_subtype_val))
          continuous_const
    · rintro (α | i)
      · refine ContinuousOn.congr (f := fun p : attachSet Z (n + 1) =>
          mkT _ (SimplexCategory.mk α.k) (by have := α.lt; simp; omega)
            (Z.map (latchSec α).op p.1.1) (simplexMap α.hom p.1.2)) ?_ fun p hp => phi_degen p α hp
        exact ((continuous_mkT _ _ _).comp (((Z.map (latchSec α).op).hom.continuous.comp
          (continuous_fst.comp continuous_subtype_val)).prodMk
          ((SimplexCategory.toTop.map α.hom).hom.continuous.comp
            (continuous_snd.comp continuous_subtype_val)))).continuousOn
      · rw [continuousOn_iff_continuous_domRestrict]
        have : (S (.inr i)).domRestrict (phiFun (Z := Z) (n + 1)) = fun p =>
            mkT _ (SimplexCategory.mk n) (by simp)
              (Z.map (SimplexCategory.δ i).op p.1.1.1) (dropFace i ⟨p.1.1.2, p.2⟩) :=
          funext fun p => phi_face p.1 i p.2
        rw [this]
        exact (continuous_mkT _ _ _).comp (((Z.map (SimplexCategory.δ i).op).hom.continuous.comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).prodMk
          ((continuous_dropFace i).comp (Continuous.subtype_mk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _)))

/-- **The attaching map `φ : P_n(Z) → Q_{n-1}(Z)`.** -/
def phi (hZ : IsCGWHSimplicial Z) (n : ℕ) : C(attachSet Z n, QT Z ((n : ℤ) - 1)) :=
  ⟨phiFun n, continuous_phiFun hZ n⟩

end StableAdams.SimplicialSpaceRealization
