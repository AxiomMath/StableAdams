module

public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Piecewise-linear interpolation on the coordinate-order triangulation

The hat function
`hat y = max 0 (1 - max_i (y_i)⁺ - max_i (y_i)⁻)` of a lattice vertex for the triangulation of
the integer grid by the simplices `0 ≤ z_{σ(1)} ≤ ⋯ ≤ z_{σ(d)} ≤ 1`.

* `hat_eq_zero_of_not`: on a unit cube only the cube's own vertices have nonzero hats;
* `sum_hat_cube`: the hats of the vertices of a unit cube form a partition of unity on it
  (layer-cake computation);
* `affOn_hat_sortedRegion`: on each simplex of the triangulation every hat function is the
  restriction of an affine map (it is a difference of two sorted coordinates, or `0`).

So interpolation `∑_w hat(N x - w) c_w` is continuous, affine on every closed grid simplex and a
convex combination of the vertex values of any grid cube containing the point.
-/

open Set Finset MeasureTheory

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Kuhn

variable {d : ℕ}

/-! ### Affine-on predicates -/

/-- `F` agrees on `R` with an affine map. -/
def AffOn {E : Type*} [AddCommGroup E] [Module ℝ E] (F : (Fin d → ℝ) → E)
    (R : Set (Fin d → ℝ)) : Prop :=
  ∃ A : (Fin d → ℝ) →ᵃ[ℝ] E, ∀ x ∈ R, F x = A x

section AffOn

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {R : Set (Fin d → ℝ)}

lemma affOn_const (c : E) : AffOn (fun _ => c) R := ⟨AffineMap.const ℝ _ c, fun _ _ => rfl⟩

lemma AffOn.add {F G : (Fin d → ℝ) → E} (hF : AffOn F R) (hG : AffOn G R) :
    AffOn (fun x => F x + G x) R := by
  obtain ⟨A, hA⟩ := hF; obtain ⟨B, hB⟩ := hG
  exact ⟨A + B, fun x hx => by show F x + G x = _; rw [hA x hx, hB x hx]; rfl⟩

lemma AffOn.sub {F G : (Fin d → ℝ) → E} (hF : AffOn F R) (hG : AffOn G R) :
    AffOn (fun x => F x - G x) R := by
  obtain ⟨A, hA⟩ := hF; obtain ⟨B, hB⟩ := hG
  exact ⟨A - B, fun x hx => by show F x - G x = _; rw [hA x hx, hB x hx]; rfl⟩

lemma affOn_sum {ι : Type*} (s : Finset ι) {F : ι → (Fin d → ℝ) → E}
    (h : ∀ i ∈ s, AffOn (F i) R) : AffOn (fun x => ∑ i ∈ s, F i x) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using affOn_const (R := R) (0 : E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A scalar affine function times a constant vector. -/
def smulConst (W : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (c : E) : (Fin d → ℝ) →ᵃ[ℝ] E where
  toFun x := W x • c
  linear := W.linear.smulRight c
  map_vadd' p v := by
    change W (v +ᵥ p) • c = W.linear v • c + W p • c
    rw [AffineMap.map_vadd, vadd_eq_add, add_smul]

lemma AffOn.smul_const {F : (Fin d → ℝ) → ℝ} (hF : AffOn F R) (c : E) :
    AffOn (fun x => F x • c) R := by
  obtain ⟨W, hW⟩ := hF
  exact ⟨smulConst W c, fun x hx => by show F x • c = _; rw [hW x hx]; rfl⟩

lemma AffOn.congr {F G : (Fin d → ℝ) → E} (hF : AffOn F R) (h : ∀ x ∈ R, F x = G x) :
    AffOn G R := by
  obtain ⟨A, hA⟩ := hF
  exact ⟨A, fun x hx => (h x hx).symm.trans (hA x hx)⟩

lemma AffOn.comp {F : (Fin d → ℝ) → E} (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) {R' : Set (Fin d → ℝ)}
    (hF : AffOn F R') (hT : MapsTo T R R') : AffOn (fun x => F (T x)) R := by
  obtain ⟨A, hA⟩ := hF
  exact ⟨A.comp T, fun x hx => hA _ (hT hx)⟩

lemma affOn_coord (i : Fin d) : AffOn (fun x : Fin d → ℝ => x i) R :=
  ⟨(LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ).toAffineMap, fun _ _ => rfl⟩

end AffOn

/-! ### The hat function -/

/-- `max(0, max_i y_i)`. -/
def pp (y : Fin d → ℝ) : ℝ := ((Finset.univ.sup fun i => (y i).toNNReal : NNReal) : ℝ)

/-- The hat function of the origin for the coordinate-order triangulation. -/
def hat (y : Fin d → ℝ) : ℝ := max 0 (1 - pp y - pp (-y))

lemma continuous_pp : Continuous (pp (d := d)) := by
  unfold pp; fun_prop

lemma continuous_hat : Continuous (hat (d := d)) := by
  unfold hat
  exact continuous_const.max ((continuous_const.sub continuous_pp).sub
    (continuous_pp.comp continuous_neg))

lemma pp_nonneg (y : Fin d → ℝ) : 0 ≤ pp y := NNReal.coe_nonneg _

lemma hat_nonneg (y : Fin d → ℝ) : 0 ≤ hat y := le_max_left _ _

lemma le_pp (y : Fin d → ℝ) (i : Fin d) : y i ≤ pp y := by
  have : (y i).toNNReal ≤ Finset.univ.sup fun i => (y i).toNNReal :=
    Finset.le_sup (f := fun i => (y i).toNNReal) (Finset.mem_univ i)
  exact (Real.le_coe_toNNReal (y i)).trans (NNReal.coe_le_coe.2 this)

lemma pp_le_iff (y : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) : pp y ≤ t ↔ ∀ i, y i ≤ t := by
  constructor
  · exact fun h i => (le_pp y i).trans h
  · intro h
    have : (Finset.univ.sup fun i => (y i).toNNReal) ≤ t.toNNReal :=
      Finset.sup_le fun i _ => Real.toNNReal_le_toNNReal (h i)
    calc pp y ≤ (t.toNNReal : ℝ) := NNReal.coe_le_coe.2 this
      _ = t := Real.coe_toNNReal t ht

lemma pp_lt_iff (y : Fin d → ℝ) {t : ℝ} (ht : 0 < t) : pp y < t ↔ ∀ i, y i < t := by
  constructor
  · exact fun h i => (le_pp y i).trans_lt h
  · intro h
    have : (Finset.univ.sup fun i => (y i).toNNReal) < t.toNNReal := by
      rw [Finset.sup_lt_iff (Real.toNNReal_pos.2 ht)]
      intro i _
      exact (Real.toNNReal_lt_toNNReal_iff ht).2 (h i)
    calc pp y < (t.toNNReal : ℝ) := NNReal.coe_lt_coe.2 this
      _ = t := Real.coe_toNNReal t ht.le

/-- The unit cube `[0,1]^d`. -/
def UnitCube : Set (Fin d → ℝ) := {z | ∀ i, z i ∈ Icc (0 : ℝ) 1}

/-- On a unit cube only its own vertices have nonzero hats. -/
lemma hat_eq_zero_of_not {z : Fin d → ℝ} (hz : z ∈ UnitCube) (u : Fin d → ℤ)
    (hu : ¬ ∀ i, u i = 0 ∨ u i = -1) : hat (z + fun i => (u i : ℝ)) = 0 := by
  push Not at hu
  obtain ⟨i, h0, h1⟩ := hu
  apply le_antisymm _ (hat_nonneg _)
  apply max_le le_rfl
  rcases (show 1 ≤ u i ∨ u i ≤ -2 by omega) with h | h
  · have hh : (1 : ℝ) ≤ u i := by exact_mod_cast h
    have := le_pp (z + fun i => (u i : ℝ)) i
    simp only [Pi.add_apply] at this
    linarith [(hz i).1, pp_nonneg (-(z + fun i => (u i : ℝ)))]
  · have hh : (u i : ℝ) ≤ -2 := by exact_mod_cast h
    have := le_pp (-(z + fun i => (u i : ℝ))) i
    simp only [Pi.neg_apply, Pi.add_apply] at this
    linarith [(hz i).2, pp_nonneg (z + fun i => (u i : ℝ))]

/-- The indicator vector of a set of coordinates. -/
def ind (S : Finset (Fin d)) : Fin d → ℝ := fun i => if i ∈ S then 1 else 0

/-! ### Partition of unity (layer cake) -/

lemma mem_layer_iff {z : Fin d → ℝ} (hz : z ∈ UnitCube) (S : Finset (Fin d)) (t : ℝ) :
    (t ∈ Ico (0 : ℝ) 1 ∧ ∀ i, (t < z i ↔ i ∈ S)) ↔
      t ∈ Ico (pp (z - ind S)) (1 - pp (-(z - ind S))) := by
  constructor
  · rintro ⟨⟨ht0, ht1⟩, h⟩
    refine ⟨(pp_le_iff _ ht0).2 fun i => ?_, ?_⟩
    · simp only [Pi.sub_apply, ind]
      split_ifs with hi
      · linarith [(hz i).2]
      · exact not_lt.mp fun h' => hi ((h i).1 (by simpa using h'))
    · have : pp (-(z - ind S)) < 1 - t := by
        rw [pp_lt_iff _ (by linarith)]
        intro i
        simp only [Pi.neg_apply, Pi.sub_apply, ind]
        split_ifs with hi
        · linarith [(h i).2 hi]
        · linarith [(hz i).1]
      linarith
  · rintro ⟨h1, h2⟩
    have ht0 : 0 ≤ t := (pp_nonneg _).trans h1
    have ht1 : t < 1 := by linarith [pp_nonneg (-(z - ind S))]
    have hlt : pp (-(z - ind S)) < 1 - t := by linarith
    rw [pp_lt_iff _ (by linarith)] at hlt
    have hle := (pp_le_iff _ ht0).1 h1
    refine ⟨⟨ht0, ht1⟩, fun i => ⟨fun h => ?_, fun hi => ?_⟩⟩
    · by_contra hi
      have := hle i
      simp only [Pi.sub_apply, ind, hi, ite_false, sub_zero] at this
      linarith
    · have := hlt i
      simp only [Pi.neg_apply, Pi.sub_apply, ind, hi, ite_true] at this
      linarith

/-- **The hats of the vertices of a unit cube form a partition of unity on it.** -/
theorem sum_hat_cube {z : Fin d → ℝ} (hz : z ∈ UnitCube) :
    ∑ S : Finset (Fin d), hat (z - ind S) = 1 := by
  classical
  let A : Finset (Fin d) → Set ℝ := fun S => {t | t ∈ Ico (0 : ℝ) 1 ∧ ∀ i, (t < z i ↔ i ∈ S)}
  have hA : ∀ S, A S = Ico (pp (z - ind S)) (1 - pp (-(z - ind S))) := fun S => by
    ext t; exact mem_layer_iff hz S t
  have hvol : ∀ S, volume (A S) = ENNReal.ofReal (hat (z - ind S)) := by
    intro S
    rw [hA, Real.volume_Ico, hat]
    by_cases h : 0 ≤ 1 - pp (z - ind S) - pp (-(z - ind S))
    · rw [max_eq_right h]; congr 1; ring
    · push Not at h
      rw [max_eq_left h.le, ENNReal.ofReal_of_nonpos (by linarith), ENNReal.ofReal_zero]
  have hU : (⋃ S ∈ (Finset.univ : Finset (Finset (Fin d))), A S) = Ico (0 : ℝ) 1 := by
    ext t
    simp only [mem_iUnion, Finset.mem_univ, exists_true_left, A, mem_ofPred_eq]
    constructor
    · rintro ⟨S, ht, -⟩; exact ht
    · intro ht
      exact ⟨Finset.univ.filter fun i => t < z i, ht, fun i => by simp⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Finset (Fin d)))) A := by
    intro S _ T _ hST
    rw [Function.onFun, Set.disjoint_left]
    rintro t ⟨-, hS⟩ ⟨-, hT⟩
    apply hST
    ext i
    exact (hS i).symm.trans (hT i)
  have hmeas : ∀ S ∈ (Finset.univ : Finset (Finset (Fin d))), MeasurableSet (A S) := by
    intro S _; rw [hA]; exact measurableSet_Ico
  have h := measure_biUnion_finset hdisj hmeas (μ := volume)
  rw [hU, Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at h
  simp only [hvol] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => hat_nonneg _)] at h
  have h' := (ENNReal.ofReal_eq_one).1 h.symm
  exact h'

/-! ### Affine on the simplices -/

/-- The simplex region `0 ≤ z_{σ 0} ≤ ⋯ ≤ z_{σ (d-1)} ≤ 1`. -/
def sortedRegion (σ : Equiv.Perm (Fin d)) : Set (Fin d → ℝ) :=
  {z | z ∈ UnitCube ∧ ∀ k l : Fin d, k ≤ l → z (σ k) ≤ z (σ l)}

lemma pp_sub_ind_eq {σ : Equiv.Perm (Fin d)} {z : Fin d → ℝ} (hz : z ∈ sortedRegion σ)
    (S : Finset (Fin d)) {k : Fin d} (hk : σ k ∉ S) (hmax : ∀ l, σ l ∉ S → l ≤ k) :
    pp (z - ind S) = z (σ k) := by
  apply le_antisymm
  · rw [pp_le_iff _ (hz.1 _).1]
    intro i
    simp only [Pi.sub_apply, ind]
    split_ifs with hi
    · linarith [(hz.1 i).2, (hz.1 (σ k)).1]
    · have := hz.2 (σ.symm i) k (hmax _ (by simpa using hi))
      simpa using this
  · have := le_pp (z - ind S) (σ k)
    simpa [ind, hk] using this

lemma pp_ind_sub_eq {σ : Equiv.Perm (Fin d)} {z : Fin d → ℝ} (hz : z ∈ sortedRegion σ)
    (S : Finset (Fin d)) {k : Fin d} (hk : σ k ∈ S) (hmin : ∀ l, σ l ∈ S → k ≤ l) :
    pp (-(z - ind S)) = 1 - z (σ k) := by
  apply le_antisymm
  · rw [pp_le_iff _ (by linarith [(hz.1 (σ k)).2])]
    intro i
    simp only [Pi.neg_apply, Pi.sub_apply, ind]
    split_ifs with hi
    · have := hz.2 k (σ.symm i) (hmin _ (by simpa using hi))
      simp at this; linarith
    · linarith [(hz.1 i).1, (hz.1 (σ k)).2]
  · have := le_pp (-(z - ind S)) (σ k)
    simp only [Pi.neg_apply, Pi.sub_apply, ind, hk, ite_true] at this
    linarith

lemma pp_sub_ind_univ {z : Fin d → ℝ} (hz : z ∈ UnitCube) :
    pp (z - ind Finset.univ) = 0 :=
  le_antisymm ((pp_le_iff _ le_rfl).2 fun i => by
    simp [ind]; linarith [(hz i).2]) (pp_nonneg _)

lemma pp_ind_empty {z : Fin d → ℝ} (hz : z ∈ UnitCube) : pp (-(z - ind ∅)) = 0 :=
  le_antisymm ((pp_le_iff _ le_rfl).2 fun i => by
    simp [ind]; linarith [(hz i).1]) (pp_nonneg _)

/-- **On every simplex of the triangulation every vertex hat is affine.** -/
theorem affOn_hat_sortedRegion (σ : Equiv.Perm (Fin d)) (S : Finset (Fin d)) :
    AffOn (fun z => hat (z - ind S)) (sortedRegion σ) := by
  classical
  -- the extreme indices
  by_cases hSc : ∃ k, σ k ∉ S
  · have hne₁ : (Finset.univ.filter fun l => σ l ∉ S).Nonempty := by
      obtain ⟨k, hk⟩ := hSc; exact ⟨k, by simpa using hk⟩
    let k₁ := (Finset.univ.filter fun l => σ l ∉ S).max' hne₁
    have hk₁ : σ k₁ ∉ S := by
      have := Finset.max'_mem (Finset.univ.filter fun l => σ l ∉ S) hne₁
      simpa using this
    have hk₁m : ∀ l, σ l ∉ S → l ≤ k₁ := fun l hl =>
      Finset.le_max' _ _ (by simpa using hl)
    by_cases hS : ∃ k, σ k ∈ S
    · have hne₀ : (Finset.univ.filter fun l => σ l ∈ S).Nonempty := by
        obtain ⟨k, hk⟩ := hS; exact ⟨k, by simpa using hk⟩
      let k₀ := (Finset.univ.filter fun l => σ l ∈ S).min' hne₀
      have hk₀ : σ k₀ ∈ S := by
        have := Finset.min'_mem (Finset.univ.filter fun l => σ l ∈ S) hne₀
        simpa using this
      have hk₀m : ∀ l, σ l ∈ S → k₀ ≤ l := fun l hl =>
        Finset.min'_le _ _ (by simpa using hl)
      have heq : ∀ z ∈ sortedRegion σ, hat (z - ind S) = max 0 (z (σ k₀) - z (σ k₁)) := by
        intro z hz
        rw [hat, pp_sub_ind_eq hz S hk₁ hk₁m, pp_ind_sub_eq hz S hk₀ hk₀m]
        congr 1; ring
      rcases lt_or_gt_of_ne (show k₁ ≠ k₀ from fun h => hk₁ (h ▸ hk₀)) with h | h
      · refine ((affOn_coord (σ k₀)).sub (affOn_coord (σ k₁))).congr fun z hz => ?_
        rw [heq z hz, max_eq_right (by linarith [hz.2 k₁ k₀ h.le])]
      · refine (affOn_const 0).congr fun z hz => ?_
        rw [heq z hz, max_eq_left (by linarith [hz.2 k₀ k₁ h.le])]
    · push Not at hS
      have hSe : S = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]; simpa using hS (σ.symm i)
      subst hSe
      refine ((affOn_const 1).sub (affOn_coord (σ k₁))).congr fun z hz => ?_
      rw [hat, pp_sub_ind_eq hz ∅ hk₁ hk₁m, pp_ind_empty hz.1,
        max_eq_right (by linarith [(hz.1 (σ k₁)).2])]
      ring
  · push Not at hSc
    have hSu : S = Finset.univ := by
      ext i; simp only [Finset.mem_univ, iff_true]; simpa using hSc (σ.symm i)
    subst hSu
    by_cases hd : ∃ k : Fin d, True
    · obtain ⟨k₀', -⟩ := hd
      let k₀ := (Finset.univ : Finset (Fin d)).min' ⟨k₀', Finset.mem_univ _⟩
      have hk₀m : ∀ l, σ l ∈ (Finset.univ : Finset (Fin d)) → k₀ ≤ l := fun l _ =>
        Finset.min'_le _ _ (Finset.mem_univ _)
      refine (affOn_coord (σ k₀)).congr fun z hz => ?_
      rw [hat, pp_sub_ind_univ hz.1, pp_ind_sub_eq hz _ (Finset.mem_univ _) hk₀m,
        max_eq_right (by linarith [(hz.1 (σ k₀)).1])]
      ring
    · push Not at hd
      refine (affOn_const 1).congr fun z hz => ?_
      have : IsEmpty (Fin d) := ⟨fun k => hd k⟩
      have h1 : pp (z - ind Finset.univ) = 0 := pp_sub_ind_univ hz.1
      have h2 : pp (-(z - ind Finset.univ)) = 0 :=
        le_antisymm ((pp_le_iff _ le_rfl).2 fun i => isEmptyElim i) (pp_nonneg _)
      rw [hat, h1, h2]; norm_num

end StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Kuhn
