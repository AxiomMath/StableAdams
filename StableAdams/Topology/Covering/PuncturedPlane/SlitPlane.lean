module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Slit planes: a contractible two-set cover of a punctured plane

Used for the asphericity of `ℂ ∖ {a₁, …, aₙ}` (the punctured fibre
lines of the elementary fibrations).

Let `a : Fin n → ℂ` have pairwise distinct real parts. The downward slit plane `slitDown a` removes the closed
rays `{aⱼ - i t | t ≥ 0}`; `slitUp a` removes the upward rays.

* **`isOpen_slitDown`**, **`contractible_slitDown`**: it is open and contractible (push up to `Im ≥ M`, then a
  straight line to `i M`);
* `slitUp` and **`contractible_slitUp`**: the same for upward rays, through `z ↦ -z`;
* **`slitDown_union_slitUp`**: together they cover exactly `ℂ ∖ {aⱼ}`;
* **`mem_inter_slit`**: their intersection is the complement of the vertical lines `Re z = Re aⱼ`;
* **`segment_subset_inter_slit`**: two points of the intersection on the same side of every vertical line are joined
  by a segment inside it (the strips are convex).
-/

noncomputable section

open Set Complex unitInterval

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {n : ℕ} (a : Fin n → ℂ)

/-- The plane minus the closed downward rays from the points `aⱼ`. -/
def slitDown : Set ℂ := {z | ∀ j, ¬ (z.re = (a j).re ∧ z.im ≤ (a j).im)}

/-- The plane minus the closed upward rays from the points `aⱼ`. -/
def slitUp : Set ℂ := {z | ∀ j, ¬ (z.re = (a j).re ∧ (a j).im ≤ z.im)}

theorem isOpen_slitDown : IsOpen (slitDown a) := by
  have : slitDown a = ⋂ j, {z : ℂ | z.re = (a j).re ∧ z.im ≤ (a j).im}ᶜ := by
    ext z; simp [slitDown]
  rw [this]
  exact isOpen_iInter_of_finite fun j =>
    ((isClosed_eq continuous_re continuous_const).inter (isClosed_le continuous_im continuous_const)).isOpen_compl

/-- A height above every point. -/
def slitHeight : ℝ := 1 + ∑ j, |(a j).im|

lemma im_lt_slitHeight (j : Fin n) : (a j).im < slitHeight a := by
  have h1 : (a j).im ≤ |(a j).im| := le_abs_self _
  have h2 : |(a j).im| ≤ ∑ k, |(a k).im| :=
    Finset.single_le_sum (f := fun k => |(a k).im|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  unfold slitHeight; linarith

lemma mem_slitDown_of_im (z : ℂ) (hz : slitHeight a ≤ z.im) : z ∈ slitDown a := fun j h => by
  linarith [h.2, im_lt_slitHeight a j]

/-- The upward push `z ↦ z + i τ max(0, M - Im z)`. -/
def pushUp (τ : ℝ) (z : ℂ) : ℂ := z + ((τ * max 0 (slitHeight a - z.im) : ℝ) : ℂ) * Complex.I

lemma pushUp_re (τ : ℝ) (z : ℂ) : (pushUp a τ z).re = z.re := by simp [pushUp]

lemma pushUp_im (τ : ℝ) (z : ℂ) : (pushUp a τ z).im = z.im + τ * max 0 (slitHeight a - z.im) := by
  simp [pushUp]

lemma pushUp_mem {τ : ℝ} (hτ : 0 ≤ τ) {z : ℂ} (hz : z ∈ slitDown a) : pushUp a τ z ∈ slitDown a := by
  intro j ⟨h1, h2⟩
  rw [pushUp_re] at h1; rw [pushUp_im] at h2
  have : 0 ≤ τ * max 0 (slitHeight a - z.im) := mul_nonneg hτ (le_max_left _ _)
  exact hz j ⟨h1, by linarith⟩

lemma pushUp_one_im (z : ℂ) : slitHeight a ≤ (pushUp a 1 z).im := by
  rw [pushUp_im, one_mul]
  rcases le_total (slitHeight a - z.im) 0 with h | h
  · rw [max_eq_left h]; linarith
  · rw [max_eq_right h]; linarith

lemma continuous_pushUp : Continuous fun p : ℝ × ℂ => pushUp a p.1 p.2 := by
  unfold pushUp
  exact continuous_snd.add ((continuous_ofReal.comp (continuous_fst.mul
    (continuous_const.max (continuous_const.sub (continuous_im.comp continuous_snd))))).mul continuous_const)

/-- The point `i M`. -/
def slitTop : slitDown a := ⟨((slitHeight a : ℝ) : ℂ) * Complex.I, mem_slitDown_of_im a _ (by simp)⟩

lemma topLine_mem (τ : I) (z : ℂ) :
    (1 - (τ : ℝ)) • pushUp a 1 z + (τ : ℝ) • (slitTop a : ℂ) ∈ slitDown a := by
  refine mem_slitDown_of_im a _ ?_
  have h1 := pushUp_one_im a z
  have hτ0 := τ.2.1; have hτ1 := τ.2.2
  simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
    slitTop, I_re, I_im, mul_one, mul_zero]
  nlinarith

/-- **The downward slit plane is contractible.** -/
theorem contractible_slitDown : ContractibleSpace (slitDown a) := by
  have : Nonempty (slitDown a) := ⟨slitTop a⟩
  rw [contractible_iff_id_nullhomotopic]
  let s : C(slitDown a, slitDown a) :=
    ⟨fun z => ⟨pushUp a 1 z, pushUp_mem a zero_le_one z.2⟩,
      ((continuous_pushUp a).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  have h1 : (ContinuousMap.id (slitDown a)).Homotopic s :=
    ⟨{ toFun := fun p => ⟨pushUp a p.1 p.2, pushUp_mem a p.1.2.1 p.2.2⟩
       continuous_toFun := ((continuous_pushUp a).comp ((continuous_subtype_val.comp continuous_fst).prodMk
         (continuous_subtype_val.comp continuous_snd))).subtype_mk _
       map_zero_left := fun z => Subtype.ext (by simp [pushUp])
       map_one_left := fun z => rfl }⟩
  have h2 : s.Homotopic (ContinuousMap.const _ (slitTop a)) :=
    ⟨{ toFun := fun p => ⟨(1 - (p.1 : ℝ)) • pushUp a 1 p.2 + (p.1 : ℝ) • (slitTop a : ℂ), topLine_mem a p.1 p.2⟩
       continuous_toFun := by
         refine Continuous.subtype_mk ?_ _
         have hp : Continuous fun p : I × slitDown a => pushUp a 1 p.2 :=
           (continuous_pushUp a).comp (f := fun p : I × slitDown a => ((1 : ℝ), (p.2 : ℂ)))
             (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
         exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hp).add
           ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
       map_zero_left := fun z => Subtype.ext (by simp [s])
       map_one_left := fun z => Subtype.ext (by simp) }⟩
  exact ⟨slitTop a, h1.trans h2⟩

lemma slitUp_eq : slitUp a = (fun z => -z) ⁻¹' slitDown (fun j => -a j) := by
  ext z
  simp only [slitUp, slitDown, mem_ofPred_eq, mem_preimage, neg_re, neg_im, neg_inj]
  refine forall_congr' fun j => not_congr ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩⟩

lemma neg_mem_slitDown {x : ℂ} (hx : x ∈ slitUp a) : -x ∈ slitDown (fun j => -a j) := by
  rw [slitUp_eq] at hx; exact hx

lemma neg_mem_slitUp {w : ℂ} (hw : w ∈ slitDown (fun j => -a j)) : -w ∈ slitUp a := by
  rw [slitUp_eq, Set.mem_preimage, neg_neg]; exact hw

/-- **The upward slit plane is contractible** (negation of the downward one for `-a`). -/
theorem contractible_slitUp : ContractibleSpace (slitUp a) := by
  have := contractible_slitDown (fun j => -a j)
  let e : slitUp a ≃ₜ slitDown (fun j => -a j) :=
    { toFun := fun z => ⟨-z.1, neg_mem_slitDown a z.2⟩
      invFun := fun w => ⟨-w.1, neg_mem_slitUp a w.2⟩
      left_inv := fun z => Subtype.ext (neg_neg _)
      right_inv := fun w => Subtype.ext (neg_neg _)
      continuous_toFun := (continuous_subtype_val.neg).subtype_mk _
      continuous_invFun := (continuous_subtype_val.neg).subtype_mk _ }
  exact e.contractibleSpace

theorem isOpen_slitUp : IsOpen (slitUp a) := by
  rw [slitUp_eq]; exact (isOpen_slitDown _).preimage continuous_neg

variable {a}

/-- **The two slit planes cover exactly the punctured plane.** -/
theorem slitDown_union_slitUp (hre : Function.Injective fun j => (a j).re) :
    slitDown a ∪ slitUp a = {z | ∀ j, z ≠ a j} := by
  ext z
  simp only [slitDown, slitUp, mem_union, mem_ofPred_eq]
  constructor
  · rintro (h | h) j rfl
    · exact h j ⟨rfl, le_rfl⟩
    · exact h j ⟨rfl, le_rfl⟩
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨⟨j, hj1, hj2⟩, ⟨k, hk1, hk2⟩⟩ := hc
    have hjk : j = k := hre (hj1.symm.trans hk1)
    subst hjk
    exact h j (Complex.ext hj1 (le_antisymm hj2 hk2))

/-- **The intersection is the complement of the vertical lines.** -/
theorem mem_inter_slit (z : ℂ) : z ∈ slitDown a ∩ slitUp a ↔ ∀ j, z.re ≠ (a j).re := by
  simp only [slitDown, slitUp, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩ j hj
    rcases le_total z.im (a j).im with h | h
    · exact h1 j ⟨hj, h⟩
    · exact h2 j ⟨hj, h⟩
  · intro h
    exact ⟨fun j hj => h j hj.1, fun j hj => h j hj.1⟩

/-- **The strips are convex**: points of the intersection on the same side of every vertical line are joined by a
segment inside it. -/
theorem segment_subset_inter_slit {z w : ℂ} (hz : z ∈ slitDown a ∩ slitUp a) (hw : w ∈ slitDown a ∩ slitUp a)
    (hside : ∀ j, z.re < (a j).re ↔ w.re < (a j).re) : segment ℝ z w ⊆ slitDown a ∩ slitUp a := by
  rintro u ⟨s, t, hs, ht, hst, rfl⟩
  rw [mem_inter_slit] at hz hw ⊢
  intro j hj
  simp only [add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hj
  have hzj := hz j; have hwj := hw j
  rcases lt_or_gt_of_ne hzj with h | h
  · have h' := (hside j).1 h
    rcases eq_or_lt_of_le hs with hs0 | hs0
    · subst hs0; simp at hst; subst hst; linarith
    · have e1 := mul_pos hs0 (sub_pos.2 h)
      have e2 := mul_nonneg ht (sub_nonneg.2 h'.le)
      have e3 : (s + t) * (a j).re = (a j).re := by rw [hst, one_mul]
      have key : s * ((a j).re - z.re) + t * ((a j).re - w.re) = 0 := by linear_combination e3 - hj
      linarith
  · have h' : (a j).re < w.re := by
      rcases lt_or_gt_of_ne hwj with h'' | h''
      · exact absurd ((hside j).2 h'') (not_lt.2 h.le)
      · exact h''
    rcases eq_or_lt_of_le hs with hs0 | hs0
    · subst hs0; simp at hst; subst hst; linarith
    · have e1 := mul_pos hs0 (sub_pos.2 h)
      have e2 := mul_nonneg ht (sub_nonneg.2 h'.le)
      have e3 : (s + t) * (a j).re = (a j).re := by rw [hst, one_mul]
      have key : s * (z.re - (a j).re) + t * (w.re - (a j).re) = 0 := by linear_combination hj - e3
      linarith

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
