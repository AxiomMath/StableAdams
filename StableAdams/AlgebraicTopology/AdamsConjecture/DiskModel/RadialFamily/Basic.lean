module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.SmashHomotopy

@[expose] public section

/-!
# The radial-parameter denominator on finite ordered block strings

For factors `X` with a radial coordinate `r : X → I`, and a **parameter** `s : Fin n → Fin n → I` (a
matrix of cluster radii on the `n` blocks, `Par n`), the denominator is

`dU r (x, s) k = min (r x_k) (min_j max (r x_j) (s j k))`.

* `dU_le`, `dU_pos`, `continuous_dU`: `dU ≤ r`, it is positive when no radius vanishes, and it is
  continuous in the string and the parameter;
* `dU_zero`: at the parameter `0` every denominator is the minimal radius `min_j r_j`;
* `permPar`, `dU_perm`: equivariance under permutations of the blocks (parameters reindexed by
  `e × e`);
* `blockU`, `dU_fuse_left`, `dU_fuse_right`: for strings `x`, `y` and parameters `s`, `t`, the
  parameter `blockU s t` (cross radii `1`) on the concatenated string gives the denominators of
  `(x, s)` and of `(y, t)`.
-/

open Topology Filter unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

/-! ### The radial-parameter denominator -/

section ultra

variable {X : Type*} [TopologicalSpace X] (c : C(X, OnePoint (Fin 1 → ℂ))) (r : C(X, I)) {n : ℕ}

/-- The parameter spaces: matrices of cluster radii on the blocks. -/
abbrev Par (n : ℕ) := Fin n → Fin n → I

/-- **The radial-parameter denominator** `min (r x_k) (min_j max (r x_j) (s j k))`. -/
def dU (q : (Fin n → X) × Par n) (k : Fin n) : ℝ :=
  min (r (q.1 k) : ℝ) (Finset.univ.inf' ⟨k, Finset.mem_univ k⟩ fun j => max (r (q.1 j) : ℝ) (q.2 j k))

lemma dU_le (q : (Fin n → X) × Par n) (k : Fin n) : dU r q k ≤ r (q.1 k) := min_le_left _ _

lemma dU_pos (q : (Fin n → X) × Par n) (h : ∀ j, (r (q.1 j) : ℝ) ≠ 0) (k : Fin n) : 0 < dU r q k := by
  have hj : ∀ j, (0 : ℝ) < r (q.1 j) := fun j => lt_of_le_of_ne (r (q.1 j)).2.1 (h j).symm
  refine lt_min (hj k) ((Finset.lt_inf'_iff _).2 fun j _ => lt_of_lt_of_le (hj j) (le_max_left _ _))

lemma continuous_dU (k : Fin n) : Continuous fun q : (Fin n → X) × Par n => dU r q k := by
  have hr : ∀ j, Continuous fun q : (Fin n → X) × Par n => (r (q.1 j) : ℝ) := fun j =>
    continuous_subtype_val.comp (r.continuous.comp ((continuous_apply j).comp continuous_fst))
  have hs : ∀ j, Continuous fun q : (Fin n → X) × Par n => (q.2 j k : ℝ) := fun j =>
    continuous_subtype_val.comp ((continuous_apply k).comp ((continuous_apply j).comp continuous_snd))
  exact (hr k).min (Continuous.finset_inf'_apply _ fun j _ => (hr j).max (hs j))

variable (hc0 : ∀ x, (r x : ℝ) = 0 → c x = OnePoint.infty) (hc1 : ∀ x, (r x : ℝ) ≠ 0 → c x ≠ OnePoint.infty)

/-! ### The parameter `0` -/

lemma dU_zero (x : Fin n → X) (k : Fin n) :
    dU r (x, fun _ _ => 0) k = Finset.univ.inf' ⟨k, Finset.mem_univ k⟩ fun j => (r (x j) : ℝ) := by
  unfold dU
  simp only [Set.Icc.coe_zero]
  have h : ∀ j, max (r (x j) : ℝ) 0 = r (x j) := fun j => max_eq_left (r (x j)).2.1
  simp only [h]
  exact min_eq_right (Finset.inf'_le _ (Finset.mem_univ k))

/-! ### Permutations -/

/-- Reindexing a string and its parameter along a permutation. -/
def permPar (e : Equiv.Perm (Fin n)) (s : Par n) : Par n := fun j k => s (e j) (e k)

lemma dU_perm (e : Equiv.Perm (Fin n)) (x : Fin n → X) (s : Par n) (k : Fin n) :
    dU r (x ∘ e, permPar e s) k = dU r (x, s) (e k) := by
  unfold dU permPar
  simp only [Function.comp_apply]
  congr 1
  apply le_antisymm
  · refine (Finset.le_inf'_iff _ _).2 fun j _ => ?_
    have := Finset.inf'_le (fun i => max (r (x (e i)) : ℝ) (s (e i) (e k))) (Finset.mem_univ (e.symm j))
    simpa using this
  · refine (Finset.le_inf'_iff _ _).2 fun j _ => Finset.inf'_le _ (Finset.mem_univ (e j))

/-! ### Fusion of blocks: strict tensor compatibility at separated parameters -/

variable {a b : ℕ}

/-- The block-diagonal parameter with cross radii `1`. -/
def blockU (s : Par a) (t : Par b) : Par (a + b) :=
  fun j k => Fin.addCases (fun j' => Fin.addCases (fun k' => s j' k') (fun _ => 1) k)
    (fun j' => Fin.addCases (fun _ => 1) (fun k' => t j' k') k) j

lemma inf'_le_one {m : ℕ} (x : Fin m → X) (s : Par m) (k : Fin m) :
    (Finset.univ.inf' ⟨k, Finset.mem_univ k⟩ fun j => max (r (x j) : ℝ) (s j k)) ≤ 1 :=
  le_trans (Finset.inf'_le _ (Finset.mem_univ k)) (max_le (r (x k)).2.2 (s k k).2.2)

lemma dU_fuse_left (x : Fin a → X) (y : Fin b → X) (s : Par a) (t : Par b) (k : Fin a) :
    dU r (Fin.append x y, blockU s t) (Fin.castAdd b k) = dU r (x, s) k := by
  unfold dU blockU
  simp only [Fin.append_left, Fin.addCases_left]
  congr 1
  apply le_antisymm
  · refine (Finset.le_inf'_iff _ _).2 fun j _ => ?_
    have := Finset.inf'_le (fun i => max (r (Fin.append x y i) : ℝ)
      (Fin.addCases (fun j' => Fin.addCases (fun k' => s j' k') (fun _ => (1 : I)) (Fin.castAdd b k))
        (fun j' => Fin.addCases (fun _ => (1 : I)) (fun k' => t j' k') (Fin.castAdd b k)) i : I))
      (Finset.mem_univ (Fin.castAdd b j))
    simpa using this
  · refine (Finset.le_inf'_iff _ _).2 fun i _ => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using Finset.inf'_le (fun j => max (r (x j) : ℝ) (s j k)) (Finset.mem_univ j)
    · simp only [Fin.append_right, Fin.addCases_right, Fin.addCases_left, Set.Icc.coe_one]
      exact le_trans (inf'_le_one r x s k) (le_max_right _ _)

lemma dU_fuse_right (x : Fin a → X) (y : Fin b → X) (s : Par a) (t : Par b) (k : Fin b) :
    dU r (Fin.append x y, blockU s t) (Fin.natAdd a k) = dU r (y, t) k := by
  unfold dU blockU
  simp only [Fin.append_right, Fin.addCases_right]
  congr 1
  apply le_antisymm
  · refine (Finset.le_inf'_iff _ _).2 fun j _ => ?_
    have := Finset.inf'_le (fun i => max (r (Fin.append x y i) : ℝ)
      (Fin.addCases (fun j' => Fin.addCases (fun k' => s j' k') (fun _ => (1 : I)) (Fin.natAdd a k))
        (fun j' => Fin.addCases (fun _ => (1 : I)) (fun k' => t j' k') (Fin.natAdd a k)) i : I))
      (Finset.mem_univ (Fin.natAdd a j))
    simpa using this
  · refine (Finset.le_inf'_iff _ _).2 fun i _ => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, Fin.addCases_left, Fin.addCases_right, Set.Icc.coe_one]
      exact le_trans (inf'_le_one r y t k) (le_max_right _ _)
    · simpa using Finset.inf'_le (fun j => max (r (y j) : ℝ) (t j k)) (Finset.mem_univ j)

end ultra

end StableAdams.ArithmeticFractureSquare.Coherent
