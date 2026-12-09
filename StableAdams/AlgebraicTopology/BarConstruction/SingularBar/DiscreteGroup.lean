module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.CGWHMonoidProduct
public import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The right-action nerve of a group

For a group `D` the **right-action nerve convention** is used: in an `n`-simplex with labels
`(g₀, …, g_{n-1})` consecutive labels compose to `gᵢ gᵢ₊₁`. It is realized as Mathlib's nerve of
`SingleObj Dᵐᵒᵖ` (`ND D`): in `SingleObj M` composition is `f ≫ g = g * f`, so in `Dᵐᵒᵖ` the label
of `f ≫ g` is `f.unop * g.unop`. The label of the `i`-th arrow is `labels x i`, and `labelEquiv`
identifies `(ND D)_n` with `Dⁿ = Fin n → D`. The faces drop an end entry or multiply adjacent
entries in the right-action order (`labels_δ_zero`, `labels_δ_succ`, the latter in Mathlib's
`Fin.contractNth` form); the labels of a degenerate simplex are given by `labels_σ'`.

`bsimp_map`: the simplicial operators of a singular bar `Bsing A` act on a simplex by precomposition
with the cosimplicial operator and postcomposition with the nerve operator.
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification

open scoped Simplicial

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Bar

/-! ### The right-action nerve `ND` -/

/-- **The right-action group nerve** `ND`, realized as the nerve of `SingleObj Dᵐᵒᵖ`. -/
abbrev ND (D : Type u) [Group D] : SSet.{u} := nerve (SingleObj Dᵐᵒᵖ)

variable {D : Type u} [Group D]

/-- The label `g_a ⋯ g_{b-1} ∈ D` of the arrow `a ⟶ b` of a string in `SingleObj Dᵐᵒᵖ`. -/
def nArr {n : ℕ} (x : ComposableArrows (SingleObj Dᵐᵒᵖ) n) (a b : Fin (n + 1)) (h : a ≤ b) : D :=
  MulOpposite.unop (show Dᵐᵒᵖ from x.map (homOfLE h))

theorem nArr_congr' {n : ℕ} (x : ComposableArrows (SingleObj Dᵐᵒᵖ) n) {a b a' b' : Fin (n + 1)}
    (h : a ≤ b) (h' : a' ≤ b') (ha : a = a') (hb : b = b') :
    nArr x a b h = nArr x a' b' h' := by
  subst ha hb; rfl

theorem nArr_trans {n : ℕ} (x : ComposableArrows (SingleObj Dᵐᵒᵖ) n) {a b c : Fin (n + 1)}
    (hab : a ≤ b) (hbc : b ≤ c) :
    nArr x a c (hab.trans hbc) = nArr x a b hab * nArr x b c hbc := by
  have : homOfLE (hab.trans hbc) = homOfLE hab ≫ homOfLE hbc := rfl
  simp only [nArr, this, x.map_comp, SingleObj.comp_as_mul]
  rfl

/-- The labels `(g₀, …, g_{n-1})` of an `n`-simplex of `ND`. -/
def labels {n : ℕ} (x : ComposableArrows (SingleObj Dᵐᵒᵖ) n) (i : Fin n) : D :=
  nArr x i.castSucc i.succ Fin.castSucc_lt_succ.le

/-- The `n`-simplex of `ND` with given labels. -/
def ofLabels {n : ℕ} (g : Fin n → D) : ComposableArrows (SingleObj Dᵐᵒᵖ) n :=
  ComposableArrows.mkOfObjOfMapSucc (fun _ => SingleObj.star Dᵐᵒᵖ)
    (fun i => (show Dᵐᵒᵖ from MulOpposite.op (g i)))

@[simp] theorem labels_ofLabels {n : ℕ} (g : Fin n → D) : labels (ofLabels g) = g := by
  funext i
  have h := ComposableArrows.mkOfObjOfMapSucc_map_succ (fun _ => SingleObj.star Dᵐᵒᵖ)
    (fun i : Fin n => (show Dᵐᵒᵖ from MulOpposite.op (g i))) i i.2
  exact congrArg MulOpposite.unop h

theorem ext_labels {n : ℕ} {x y : ComposableArrows (SingleObj Dᵐᵒᵖ) n}
    (h : labels x = labels y) : x = y := by
  refine ComposableArrows.ext (fun _ => rfl) (fun i hi => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg MulOpposite.op (congrFun h ⟨i, hi⟩)

@[simp] theorem ofLabels_labels {n : ℕ} (x : ComposableArrows (SingleObj Dᵐᵒᵖ) n) :
    ofLabels (labels x) = x :=
  ext_labels (labels_ofLabels _)

/-- **`(ND)_n = Dⁿ`**: an `n`-simplex of `ND` is its tuple of labels. -/
def labelEquiv (n : ℕ) : (ND D) _⦋n⦌ ≃ (Fin n → D) where
  toFun := labels
  invFun := ofLabels
  left_inv := ofLabels_labels
  right_inv := labels_ofLabels

theorem labelEquiv_apply {n : ℕ} (x : (ND D) _⦋n⦌) : labelEquiv n x = labels x := rfl

theorem labelEquiv_symm_apply {n : ℕ} (g : Fin n → D) :
    (labelEquiv (D := D) n).symm g = ofLabels g := rfl

/-! ### Faces and degeneracies of `ND` -/

private lemma val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    ((p.succAbove i : Fin (n + 1)) : ℕ) = if (i : ℕ) < p then (i : ℕ) else (i : ℕ) + 1 := by
  by_cases h : (i : ℕ) < p
  · simp only [h, ↓reduceIte]
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; simp
  · simp only [h, ↓reduceIte]
    rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]; simp

theorem labels_mul_succ {n : ℕ} (x : ComposableArrows (SingleObj Dᵐᵒᵖ) (n + 1)) (k : Fin n) :
    labels x k.castSucc * labels x k.succ =
      nArr x k.castSucc.castSucc k.succ.succ
        (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega) := by
  have h1 : k.castSucc.castSucc ≤ k.castSucc.succ := Fin.castSucc_lt_succ.le
  have h2 : k.castSucc.succ ≤ k.succ.succ := by simp [Fin.le_def]
  rw [nArr_congr' x _ (h1.trans h2) rfl rfl, nArr_trans x h1 h2]
  unfold labels
  congr 1

theorem labels_δ {n : ℕ} (j : Fin (n + 2)) (x : (ND D) _⦋n + 1⦌) (k : Fin n) :
    labels ((ND D).δ j x) k = nArr x (j.succAbove k.castSucc) (j.succAbove k.succ)
      ((Fin.strictMono_succAbove j).monotone Fin.castSucc_lt_succ.le) := rfl

/-- The face `d₀` drops the first label. -/
theorem labels_δ_zero {n : ℕ} (x : (ND D) _⦋n + 1⦌) :
    labels ((ND D).δ 0 x) = fun k => labels x k.succ := by
  funext k
  rw [labels_δ]
  exact nArr_congr' _ _ _ (by ext; simp) (by ext; simp)

/-- The face `d_{j+1}` multiplies the adjacent labels `g_j g_{j+1}` (right-action order); for
`j = n` it drops the last label. This is Mathlib's `Fin.contractNth j (· * ·)`. -/
theorem labels_δ_succ {n : ℕ} (j : Fin (n + 1)) (x : (ND D) _⦋n + 1⦌) :
    labels ((ND D).δ j.succ x) = Fin.contractNth j (· * ·) (labels x) := by
  funext k
  rw [labels_δ]
  unfold Fin.contractNth
  have h1 := val_succAbove j.succ k.castSucc
  have h2 := val_succAbove j.succ k.succ
  simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
  split_ifs with hlt heq
  · exact nArr_congr' _ _ _ (by ext; simp only [Fin.val_castSucc]; split_ifs at h1 <;> omega)
      (by ext; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs at h2 <;> omega)
  · have hk : (k : ℕ) = j := heq
    refine Eq.trans ?_ (labels_mul_succ x k).symm
    exact nArr_congr' _ _ _ (by ext; simp only [Fin.val_castSucc]; split_ifs at h1 <;> omega)
      (by ext; simp only [Fin.val_succ]; split_ifs at h2 <;> omega)
  · exact nArr_congr' _ _ _
      (by ext; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs at h1 <;> omega)
      (by ext; simp only [Fin.val_succ]; split_ifs at h2 <;> omega)

theorem labels_σ' {n : ℕ} (j : Fin (n + 1)) (x : (ND D) _⦋n⦌) (k : Fin (n + 1)) :
    labels ((ND D).σ j x) k = nArr x (j.predAbove k.castSucc) (j.predAbove k.succ)
      (Fin.predAbove_right_monotone j Fin.castSucc_lt_succ.le) := rfl

/-! ### The simplicial operators of `B_sing` -/

/-- The simplicial operators of `B_sing` act on a simplex by precomposition with the cosimplicial
operator and postcomposition with the nerve operator. -/
theorem bsimp_map (A : ContArrowCat.{u}) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : (Bsing A).obj m)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    bsimp ((Bsing A).map θ x) t =
      (nerve A.Obj).map θ (bsimp x (SimplexCategory.toTop.map θ.unop t)) := rfl

end StableAdams.ArithmeticFractureSquare.Bar
