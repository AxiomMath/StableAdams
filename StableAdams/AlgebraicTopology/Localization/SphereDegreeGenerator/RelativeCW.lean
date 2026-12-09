module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.PointSet
public import StableAdams.Topology.CWComplex.Attachment.OneCellRecognition
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.CWComplex.Abstract.PointSetTopology

@[expose] public section

/-!
# The generators are finite relative CW complexes

Every `j ∈ J` is a finite
relative CW cofibration whose relative cells have dimensions `n + k` and `n + k + 1`.

For `j_{s,n,k} : (B ∧ ∂I^k₊) ⊔_{S^n ∧ ∂I^k₊} (S^n ∧ I^k₊) → B ∧ I^k₊`,
the relative cells are

* the `(n + k)`-cell `I^n × I^k → B ∧ I^k₊`, `(y, t) ↦ [top [y], t]` (top sphere times the cube),
  attached to the source; its image together with the source is `S₁ = range j ∪ range χ₁`;
* the `(n + k + 1)`-cell `I^n × I × I^k → B ∧ I^k₊`, `(y, τ, t) ↦ [[[y], τ], t]` (the cylinder cell
  times the cube), attached to `S₁`.

Both steps are recognized as categorical one-cell attachments by `oneCellAttachCells` (compact
source, Hausdorff target, open cell injective and disjoint from the old space), and `jRelCW` is
the resulting `TopCat.RelativeCWComplex (TopCat.ofHom (jMap s n k))`. Cells are read in the
sup-norm ball through the affine coordinates `b ↦ (b + 1)/2`.
-/

open CategoryTheory HomotopicalAlgebra Topology Set Metric unitInterval StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

/-! ### Cube coordinates on the closed ball -/

section Ball

variable {m : ℕ}

theorem abs_coord_le (b : closedBall (0 : Fin m → ℝ) 1) (i : Fin m) :
    |(b : Fin m → ℝ) i| ≤ 1 := by
  have := norm_le_pi_norm (b : Fin m → ℝ) i
  rw [Real.norm_eq_abs] at this
  exact this.trans (mem_closedBall_zero_iff.1 b.2)

/-- The cube coordinate `(b i + 1) / 2 ∈ I`. -/
def ballCoord (b : closedBall (0 : Fin m → ℝ) 1) (i : Fin m) : I :=
  ⟨((b : Fin m → ℝ) i + 1) / 2, by
    have := abs_le.1 (abs_coord_le b i)
    constructor <;> linarith [this.1, this.2]⟩

theorem coe_ballCoord (b : closedBall (0 : Fin m → ℝ) 1) (i : Fin m) :
    (ballCoord b i : ℝ) = ((b : Fin m → ℝ) i + 1) / 2 := rfl

theorem continuous_ballCoord (i : Fin m) : Continuous fun b : closedBall (0 : Fin m → ℝ) 1 =>
    ballCoord b i :=
  ((((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const
    2).subtype_mk _

theorem ballCoord_bd_iff (b : closedBall (0 : Fin m → ℝ) 1) (i : Fin m) :
    (ballCoord b i = 0 ∨ ballCoord b i = 1) ↔ |(b : Fin m → ℝ) i| = 1 := by
  rw [Subtype.ext_iff, Subtype.ext_iff, coe_ballCoord, Set.Icc.coe_zero, Set.Icc.coe_one,
    abs_eq zero_le_one]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; rw [h]; norm_num
    · left; rw [h]; norm_num

theorem ballCoord_inj {b b' : closedBall (0 : Fin m → ℝ) 1} {i : Fin m}
    (h : ballCoord b i = ballCoord b' i) : (b : Fin m → ℝ) i = (b' : Fin m → ℝ) i := by
  have := congrArg Subtype.val h
  rw [coe_ballCoord, coe_ballCoord] at this
  linarith

theorem norm_lt_one_iff (b : closedBall (0 : Fin m → ℝ) 1) :
    ‖(b : Fin m → ℝ)‖ < 1 ↔ ∀ i, |(b : Fin m → ℝ) i| < 1 := by
  rw [pi_norm_lt_iff zero_lt_one]
  simp only [Real.norm_eq_abs]

theorem exists_abs_eq_one (b : closedBall (0 : Fin m → ℝ) 1) (hb : ‖(b : Fin m → ℝ)‖ = 1) :
    ∃ i, |(b : Fin m → ℝ) i| = 1 := by
  by_contra h
  push Not at h
  have : ‖(b : Fin m → ℝ)‖ < 1 := (norm_lt_one_iff b).2 fun i =>
    lt_of_le_of_ne (abs_coord_le b i) (h i)
  exact this.ne hb

/-- The ball coordinate `2 y - 1` of a cube coordinate. -/
def cubeToBallCoord (y : I) : ℝ := 2 * (y : ℝ) - 1

theorem abs_cubeToBallCoord_le (y : I) : |cubeToBallCoord y| ≤ 1 := by
  rw [abs_le, cubeToBallCoord]
  constructor <;> linarith [y.2.1, y.2.2]

theorem ballCoord_eq_of {b : closedBall (0 : Fin m → ℝ) 1} {i : Fin m} {y : I}
    (h : (b : Fin m → ℝ) i = cubeToBallCoord y) : ballCoord b i = y := by
  apply Subtype.ext
  rw [coe_ballCoord, h, cubeToBallCoord]
  ring

theorem mem_closedBall_of_coords {v : Fin m → ℝ} (h : ∀ i, |v i| ≤ 1) :
    v ∈ closedBall (0 : Fin m → ℝ) 1 := by
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by rw [Real.norm_eq_abs]; exact h i

end Ball

/-! ### The two cells -/

section Coords

variable (n k : ℕ)

/-- The sphere coordinates of the `(n + k)`-cell. -/
def y₁ (b : closedBall (0 : Fin (n + k) → ℝ) 1) : Cube n := fun i => ballCoord b (Fin.castAdd k i)

/-- The cube coordinates of the `(n + k)`-cell. -/
def t₁ (b : closedBall (0 : Fin (n + k) → ℝ) 1) : Cube k := fun j => ballCoord b (Fin.natAdd n j)

/-- The sphere coordinates of the `(n + k + 1)`-cell. -/
def y₂ (b : closedBall (0 : Fin (n + k + 1) → ℝ) 1) : Cube n :=
  fun i => ballCoord b (Fin.castSucc (Fin.castAdd k i))

/-- The cylinder coordinate of the `(n + k + 1)`-cell. -/
def τ₂ (b : closedBall (0 : Fin (n + k + 1) → ℝ) 1) : I := ballCoord b (Fin.last (n + k))

/-- The cube coordinates of the `(n + k + 1)`-cell. -/
def t₂ (b : closedBall (0 : Fin (n + k + 1) → ℝ) 1) : Cube k :=
  fun j => ballCoord b (Fin.castSucc (Fin.natAdd n j))

theorem continuous_y₁ : Continuous (y₁ n k) := continuous_pi fun _ => continuous_ballCoord _
theorem continuous_t₁ : Continuous (t₁ n k) := continuous_pi fun _ => continuous_ballCoord _
theorem continuous_y₂ : Continuous (y₂ n k) := continuous_pi fun _ => continuous_ballCoord _
theorem continuous_τ₂ : Continuous (τ₂ n k) := continuous_ballCoord _
theorem continuous_t₂ : Continuous (t₂ n k) := continuous_pi fun _ => continuous_ballCoord _

/-! #### Boundary and interior in cube coordinates -/

theorem bd₁ (b : closedBall (0 : Fin (n + k) → ℝ) 1) (hb : ‖(b : Fin (n + k) → ℝ)‖ = 1) :
    y₁ n k b ∈ cubeBoundary n ∨ t₁ n k b ∈ cubeBoundary k := by
  obtain ⟨i, hi⟩ := exists_abs_eq_one b hb
  induction i using Fin.addCases with
  | left i => exact Or.inl ⟨i, (ballCoord_bd_iff b _).2 hi⟩
  | right j => exact Or.inr ⟨j, (ballCoord_bd_iff b _).2 hi⟩

theorem int₁ (b : closedBall (0 : Fin (n + k) → ℝ) 1) (hb : ‖(b : Fin (n + k) → ℝ)‖ < 1) :
    y₁ n k b ∉ cubeBoundary n ∧ t₁ n k b ∉ cubeBoundary k := by
  have h := (norm_lt_one_iff b).1 hb
  refine ⟨fun ⟨i, hi⟩ => (h _).ne ((ballCoord_bd_iff b _).1 hi),
    fun ⟨j, hj⟩ => (h _).ne ((ballCoord_bd_iff b _).1 hj)⟩

theorem ext₁ {b b' : closedBall (0 : Fin (n + k) → ℝ) 1} (hy : y₁ n k b = y₁ n k b')
    (ht : t₁ n k b = t₁ n k b') : b = b' := by
  apply Subtype.ext
  funext i
  induction i using Fin.addCases with
  | left i => exact ballCoord_inj (congrFun hy i)
  | right j => exact ballCoord_inj (congrFun ht j)

theorem bd₂ (b : closedBall (0 : Fin (n + k + 1) → ℝ) 1)
    (hb : ‖(b : Fin (n + k + 1) → ℝ)‖ = 1) :
    y₂ n k b ∈ cubeBoundary n ∨ τ₂ n k b = 0 ∨ τ₂ n k b = 1 ∨ t₂ n k b ∈ cubeBoundary k := by
  obtain ⟨i, hi⟩ := exists_abs_eq_one b hb
  induction i using Fin.lastCases with
  | last =>
    rcases (ballCoord_bd_iff b _).2 hi with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  | cast i =>
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, (ballCoord_bd_iff b _).2 hi⟩
    | right j => exact Or.inr (Or.inr (Or.inr ⟨j, (ballCoord_bd_iff b _).2 hi⟩))

theorem int₂ (b : closedBall (0 : Fin (n + k + 1) → ℝ) 1)
    (hb : ‖(b : Fin (n + k + 1) → ℝ)‖ < 1) :
    y₂ n k b ∉ cubeBoundary n ∧ τ₂ n k b ≠ 0 ∧ τ₂ n k b ≠ 1 ∧ t₂ n k b ∉ cubeBoundary k := by
  have h := (norm_lt_one_iff b).1 hb
  refine ⟨fun ⟨i, hi⟩ => (h _).ne ((ballCoord_bd_iff b _).1 hi),
    fun h0 => (h _).ne ((ballCoord_bd_iff b _).1 (Or.inl h0)),
    fun h1 => (h _).ne ((ballCoord_bd_iff b _).1 (Or.inr h1)),
    fun ⟨j, hj⟩ => (h _).ne ((ballCoord_bd_iff b _).1 hj)⟩

theorem ext₂ {b b' : closedBall (0 : Fin (n + k + 1) → ℝ) 1} (hy : y₂ n k b = y₂ n k b')
    (hτ : τ₂ n k b = τ₂ n k b') (ht : t₂ n k b = t₂ n k b') : b = b' := by
  apply Subtype.ext
  funext i
  induction i using Fin.lastCases with
  | last => exact ballCoord_inj hτ
  | cast i =>
    induction i using Fin.addCases with
    | left i => exact ballCoord_inj (congrFun hy i)
    | right j => exact ballCoord_inj (congrFun ht j)

/-- The ball point with cube coordinates `(y, t)`. -/
def ballOf₁ (y : Cube n) (t : Cube k) : closedBall (0 : Fin (n + k) → ℝ) 1 :=
  ⟨Fin.addCases (fun i => cubeToBallCoord (y i)) (fun j => cubeToBallCoord (t j)),
    mem_closedBall_of_coords fun i => by
      induction i using Fin.addCases with
      | left i => simpa using abs_cubeToBallCoord_le (y i)
      | right j => simpa using abs_cubeToBallCoord_le (t j)⟩

theorem y₁_ballOf₁ (y : Cube n) (t : Cube k) : y₁ n k (ballOf₁ n k y t) = y :=
  funext fun i => ballCoord_eq_of (by simp [ballOf₁])

theorem t₁_ballOf₁ (y : Cube n) (t : Cube k) : t₁ n k (ballOf₁ n k y t) = t :=
  funext fun j => ballCoord_eq_of (by simp [ballOf₁])

/-- The ball point with cube coordinates `(y, τ, t)`. -/
def ballOf₂ (y : Cube n) (τ : I) (t : Cube k) : closedBall (0 : Fin (n + k + 1) → ℝ) 1 :=
  ⟨Fin.lastCases (cubeToBallCoord τ)
      (Fin.addCases (fun i => cubeToBallCoord (y i)) (fun j => cubeToBallCoord (t j))),
    mem_closedBall_of_coords fun i => by
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last]
        exact abs_cubeToBallCoord_le τ
      | cast i =>
        simp only [Fin.lastCases_castSucc]
        induction i using Fin.addCases with
        | left i =>
          simp only [Fin.addCases_left]
          exact abs_cubeToBallCoord_le (y i)
        | right j =>
          simp only [Fin.addCases_right]
          exact abs_cubeToBallCoord_le (t j)⟩

theorem y₂_ballOf₂ (y : Cube n) (τ : I) (t : Cube k) : y₂ n k (ballOf₂ n k y τ t) = y :=
  funext fun i => ballCoord_eq_of
    (by simp only [ballOf₂, Fin.lastCases_castSucc, Fin.addCases_left])

theorem τ₂_ballOf₂ (y : Cube n) (τ : I) (t : Cube k) : τ₂ n k (ballOf₂ n k y τ t) = τ :=
  ballCoord_eq_of (by simp only [ballOf₂, Fin.lastCases_last])

theorem t₂_ballOf₂ (y : Cube n) (τ : I) (t : Cube k) : t₂ n k (ballOf₂ n k y τ t) = t :=
  funext fun j => ballCoord_eq_of
    (by simp only [ballOf₂, Fin.lastCases_castSucc, Fin.addCases_right])

end Coords

section Cells

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

/-- The characteristic map of the `(n + k)`-cell, `(y, t) ↦ [top [y], t]`. -/
def χ₁ : C(closedBall (0 : Fin (n + k) → ℝ) 1, SphereDegree.jTarget.{u} s n k) :=
  ⟨fun b => tpt.{u} s n k (top s n (sphereMk n (y₁ n k b))) (t₁ n k b),
    (continuous_smk.{u} (SphereDegree.bBase s n)).comp
      (((top s n).continuous.comp ((sphereMk n).continuous.comp (continuous_y₁ n k))).prodMk
        (continuous_t₁ n k))⟩

/-- The characteristic map of the `(n + k + 1)`-cell, `(y, τ, t) ↦ [[[y], τ], t]`. -/
def χ₂ : C(closedBall (0 : Fin (n + k + 1) → ℝ) 1, SphereDegree.jTarget.{u} s n k) :=
  ⟨fun b => tpt.{u} s n k (cpt s n (sphereMk n (y₂ n k b), τ₂ n k b)) (t₂ n k b),
    (continuous_smk.{u} (SphereDegree.bBase s n)).comp
      (((cpt s n).continuous.comp (((sphereMk n).continuous.comp (continuous_y₂ n k)).prodMk
        (continuous_τ₂ n k))).prodMk (continuous_t₂ n k))⟩

theorem χ₁_apply (b : closedBall (0 : Fin (n + k) → ℝ) 1) :
    χ₁.{u} s n k b = tpt.{u} s n k (top s n (sphereMk n (y₁ n k b))) (t₁ n k b) := rfl

theorem χ₂_apply (b : closedBall (0 : Fin (n + k + 1) → ℝ) 1) :
    χ₂.{u} s n k b = tpt.{u} s n k (cpt s n (sphereMk n (y₂ n k b), τ₂ n k b)) (t₂ n k b) := rfl

theorem sphereMk_ne_base {y : Cube n} (hy : y ∉ cubeBoundary n) : sphereMk n y ≠ sphereBase n :=
  fun h => hy ((SphereDegree.sphereMk_eq_base_iff n y).1 h)

/-! #### The intermediate stage `S₁ = range j ∪ range χ₁` -/

/-- The source together with the `(n + k)`-cell. -/
def S₁ : Set (SphereDegree.jTarget.{u} s n k) :=
  range (SphereDegree.jMap.{u} s n k) ∪ range (χ₁.{u} s n k)

theorem χ₁_mem_range_of_bd (b : closedBall (0 : Fin (n + k) → ℝ) 1)
    (hb : ‖(b : Fin (n + k) → ℝ)‖ = 1) : χ₁.{u} s n k b ∈ range (SphereDegree.jMap.{u} s n k) := by
  rw [mem_range_jMap_iff, χ₁_apply]
  rcases bd₁ n k b hb with hy | ht
  · left
    rw [sphereMk_boundary hy, top_base]
    exact smk_base.{u} _ _
  · exact Or.inr (Or.inl ⟨_, _, ht, rfl⟩)

theorem χ₁_notMem_range (b : closedBall (0 : Fin (n + k) → ℝ) 1)
    (hb : ‖(b : Fin (n + k) → ℝ)‖ < 1) : χ₁.{u} s n k b ∉ range (SphereDegree.jMap.{u} s n k) := by
  obtain ⟨hy, ht⟩ := int₁ n k b hb
  have hz := sphereMk_ne_base n hy
  have htop : top s n (sphereMk n (y₁ n k b)) ≠ SphereDegree.bBase s n :=
    fun h => hz ((top_eq_bBase_iff s n _).1 h)
  rw [mem_range_jMap_iff, χ₁_apply]
  rintro (h | ⟨b', t', ht', h⟩ | ⟨x, t', h⟩)
  · exact htop ((smk_eq_base_iff.{u} _).1 h)
  · rcases (smk_eq_iff.{u} _).1 h with ⟨-, rfl⟩ | ⟨h, -⟩
    · exact ht ht'
    · exact htop h
  · rcases (smk_eq_iff.{u} _).1 h with ⟨h, -⟩ | ⟨h, -⟩
    · exact hz ((top_eq_i_iff s n _ _).1 h).1
    · exact htop h

theorem χ₁_inj (b b' : closedBall (0 : Fin (n + k) → ℝ) 1) (hb : ‖(b : Fin (n + k) → ℝ)‖ < 1)
    (_hb' : ‖(b' : Fin (n + k) → ℝ)‖ < 1) (h : χ₁.{u} s n k b = χ₁.{u} s n k b') : b = b' := by
  obtain ⟨hy, -⟩ := int₁ n k b hb
  have hz := sphereMk_ne_base n hy
  rw [χ₁_apply, χ₁_apply] at h
  rcases (smk_eq_iff.{u} _).1 h with ⟨h₁, h₂⟩ | ⟨h, -⟩
  · exact ext₁ n k (sphereMk_inj n hy (top_injective s n h₁)) h₂
  · exact absurd ((top_eq_bBase_iff s n _).1 h) hz

theorem isCompact_S₁ : IsCompact (S₁.{u} s n k) :=
  (isCompact_range (SphereDegree.jMap.{u} s n k).continuous).union
    (isCompact_range (χ₁.{u} s n k).continuous)

instance compactSpace_S₁ : CompactSpace (S₁.{u} s n k) :=
  isCompact_iff_compactSpace.1 (isCompact_S₁.{u} s n k)

/-- `j : A → S₁`. -/
def f₁ : C(SphereDegree.jSource.{u} s n k, S₁.{u} s n k) :=
  ⟨fun a => ⟨SphereDegree.jMap.{u} s n k a, Or.inl ⟨a, rfl⟩⟩,
    (SphereDegree.jMap.{u} s n k).continuous.subtype_mk _⟩

/-- `χ₁ : D^{n+k} → S₁`. -/
def χ₁' : C(closedBall (0 : Fin (n + k) → ℝ) 1, S₁.{u} s n k) :=
  ⟨fun b => ⟨χ₁.{u} s n k b, Or.inr ⟨b, rfl⟩⟩, (χ₁.{u} s n k).continuous.subtype_mk _⟩

/-- `S₁ ⊆ B ∧ I^k₊`. -/
def f₂ : C(S₁.{u} s n k, SphereDegree.jTarget.{u} s n k) := ⟨Subtype.val, continuous_subtype_val⟩

theorem f₁_injective : Function.Injective (f₁.{u} s n k) := fun _ _ h =>
  jMap_injective.{u} s n k (congrArg Subtype.val h)

theorem hbd₁ (b : closedBall (0 : Fin (n + k) → ℝ) 1) (hb : ‖(b : Fin (n + k) → ℝ)‖ = 1) :
    χ₁'.{u} s n k b ∈ range (f₁.{u} s n k) := by
  obtain ⟨q, hq⟩ := χ₁_mem_range_of_bd.{u} s n k b hb
  exact ⟨q, Subtype.ext hq⟩

theorem hinj₁ (b b' : closedBall (0 : Fin (n + k) → ℝ) 1) (hb : ‖(b : Fin (n + k) → ℝ)‖ < 1)
    (hb' : ‖(b' : Fin (n + k) → ℝ)‖ < 1) (h : χ₁'.{u} s n k b = χ₁'.{u} s n k b') : b = b' :=
  χ₁_inj.{u} s n k b b' hb hb' (congrArg Subtype.val h)

theorem hdisj₁ (b : closedBall (0 : Fin (n + k) → ℝ) 1) (hb : ‖(b : Fin (n + k) → ℝ)‖ < 1) :
    χ₁'.{u} s n k b ∉ range (f₁.{u} s n k) := by
  rintro ⟨q, hq⟩
  exact χ₁_notMem_range.{u} s n k b hb ⟨q, congrArg Subtype.val hq⟩

theorem hcov₁ (p : S₁.{u} s n k) : p ∈ range (f₁.{u} s n k) ∨ p ∈ range (χ₁'.{u} s n k) := by
  obtain ⟨p, hp⟩ := p
  rcases hp with ⟨q, rfl⟩ | ⟨b, rfl⟩
  · exact Or.inl ⟨q, rfl⟩
  · exact Or.inr ⟨b, rfl⟩

/-! #### The second cell -/

theorem χ₂_mem_S₁_of_bd (b : closedBall (0 : Fin (n + k + 1) → ℝ) 1)
    (hb : ‖(b : Fin (n + k + 1) → ℝ)‖ = 1) : χ₂.{u} s n k b ∈ S₁.{u} s n k := by
  rw [χ₂_apply]
  rcases bd₂ n k b hb with hy | h0 | h1 | ht
  · left
    rw [mem_range_jMap_iff, sphereMk_boundary hy, cpt_base]
    exact Or.inl (smk_base.{u} _ _)
  · left
    rw [h0, cpt_zero]
    exact ⟨_, jMap_srcR.{u} s n k _ _⟩
  · right
    rw [h1, cpt_one]
    obtain ⟨y', hy'⟩ := Quot.exists_rep (SphereDegree.degreeMap s n (sphereMk n (y₂ n k b)))
    refine ⟨ballOf₁ n k y' (t₂ n k b), ?_⟩
    rw [χ₁_apply, y₁_ballOf₁, t₁_ballOf₁]
    change tpt.{u} s n k (top s n (Quot.mk _ y')) _ = _
    rw [hy']
  · left
    rw [mem_range_jMap_iff]
    exact Or.inr (Or.inl ⟨_, _, ht, rfl⟩)

theorem χ₂_notMem_S₁ (b : closedBall (0 : Fin (n + k + 1) → ℝ) 1)
    (hb : ‖(b : Fin (n + k + 1) → ℝ)‖ < 1) : χ₂.{u} s n k b ∉ S₁.{u} s n k := by
  obtain ⟨hy, h0, h1, ht⟩ := int₂ n k b hb
  have hz := sphereMk_ne_base n hy
  have hp : (sphereMk n (y₂ n k b), τ₂ n k b) ∉ cylEnds (sphereBase n) := by
    rw [mem_cylEnds_iff]
    rintro (h | h | h)
    · exact hz h
    · exact h0 h
    · exact h1 h
  have hne : cpt s n (sphereMk n (y₂ n k b), τ₂ n k b) ≠ SphereDegree.bBase s n :=
    cpt_ne_i s n hp (sphereBase n)
  rw [χ₂_apply]
  rintro (hr | ⟨b', hb'⟩)
  · rw [mem_range_jMap_iff] at hr
    rcases hr with h | ⟨b'', t', ht', h⟩ | ⟨x, t', h⟩
    · exact hne ((smk_eq_base_iff.{u} _).1 h)
    · rcases (smk_eq_iff.{u} _).1 h with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact ht ht'
      · exact hne h
    · rcases (smk_eq_iff.{u} _).1 h with ⟨h, -⟩ | ⟨h, -⟩
      · exact cpt_ne_i s n hp x h
      · exact hne h
  · rw [χ₁_apply] at hb'
    rcases (smk_eq_iff.{u} _).1 hb' with ⟨h, -⟩ | ⟨-, h⟩
    · exact cpt_ne_top s n hp _ h.symm
    · exact hne h

theorem χ₂_inj (b b' : closedBall (0 : Fin (n + k + 1) → ℝ) 1)
    (hb : ‖(b : Fin (n + k + 1) → ℝ)‖ < 1) (_hb' : ‖(b' : Fin (n + k + 1) → ℝ)‖ < 1)
    (h : χ₂.{u} s n k b = χ₂.{u} s n k b') : b = b' := by
  obtain ⟨hy, h0, h1, -⟩ := int₂ n k b hb
  have hz := sphereMk_ne_base n hy
  have hp : (sphereMk n (y₂ n k b), τ₂ n k b) ∉ cylEnds (sphereBase n) := by
    rw [mem_cylEnds_iff]
    rintro (h | h | h)
    · exact hz h
    · exact h0 h
    · exact h1 h
  rw [χ₂_apply, χ₂_apply] at h
  rcases (smk_eq_iff.{u} _).1 h with ⟨h₁, h₂⟩ | ⟨h, -⟩
  · have hpp := cpt_inj s n hp h₁
    exact ext₂ n k (sphereMk_inj n hy (congrArg Prod.fst hpp)) (congrArg Prod.snd hpp) h₂
  · exact absurd h (cpt_ne_i s n hp (sphereBase n))

theorem hbd₂ (b : closedBall (0 : Fin (n + k + 1) → ℝ) 1)
    (hb : ‖(b : Fin (n + k + 1) → ℝ)‖ = 1) : χ₂.{u} s n k b ∈ range (f₂.{u} s n k) :=
  ⟨⟨_, χ₂_mem_S₁_of_bd.{u} s n k b hb⟩, rfl⟩

theorem hdisj₂ (b : closedBall (0 : Fin (n + k + 1) → ℝ) 1)
    (hb : ‖(b : Fin (n + k + 1) → ℝ)‖ < 1) : χ₂.{u} s n k b ∉ range (f₂.{u} s n k) := by
  rintro ⟨p, hp⟩
  exact χ₂_notMem_S₁.{u} s n k b hb (hp ▸ p.2)

theorem hcov₂ (p : SphereDegree.jTarget.{u} s n k) :
    p ∈ range (f₂.{u} s n k) ∨ p ∈ range (χ₂.{u} s n k) := by
  have hS : ∀ p ∈ S₁.{u} s n k, p ∈ range (f₂.{u} s n k) := fun p hp => ⟨⟨p, hp⟩, rfl⟩
  rcases smash_cases.{u} _ p with rfl | ⟨b, t, rfl⟩
  · exact Or.inl (hS _ (Or.inl ⟨_, jMap_base'.{u} s n k⟩))
  · rcases B_cases s n b with ⟨⟨x, τ⟩, rfl⟩ | ⟨z, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨y, rfl⟩ := Quot.exists_rep x
      refine Or.inr ⟨ballOf₂ n k y τ t, ?_⟩
      rw [χ₂_apply, y₂_ballOf₂, τ₂_ballOf₂, t₂_ballOf₂]
      rfl
    · obtain ⟨y, rfl⟩ := Quot.exists_rep z
      refine Or.inl (hS _ (Or.inr ⟨ballOf₁ n k y t, ?_⟩))
      rw [χ₁_apply, y₁_ballOf₁, t₁_ballOf₁]
      rfl
    · exact Or.inl (hS _ (Or.inl ⟨_, jMap_srcR.{u} s n k x t⟩))

theorem f₂_injective : Function.Injective (f₂.{u} s n k) := Subtype.val_injective

/-! ### The relative CW structure -/

/-- The attachment of the `(n + k)`-cell. -/
def attach₁ : AttachCells.{0} (TopCat.RelativeCWComplex.basicCell (n + k))
    (TopCat.ofHom (f₁.{u} s n k)) :=
  oneCellAttachCells (f₁.{u} s n k) (f₁_injective.{u} s n k) (χ₁'.{u} s n k) (hbd₁.{u} s n k)
    (hinj₁.{u} s n k) (hdisj₁.{u} s n k) (hcov₁.{u} s n k)

/-- The attachment of the `(n + k + 1)`-cell. -/
def attach₂ : AttachCells.{0} (TopCat.RelativeCWComplex.basicCell (n + k + 1))
    (TopCat.ofHom (f₂.{u} s n k)) :=
  oneCellAttachCells (f₂.{u} s n k) (f₂_injective.{u} s n k) (χ₂.{u} s n k) (hbd₂.{u} s n k)
    (χ₂_inj.{u} s n k) (hdisj₂.{u} s n k) (hcov₂.{u} s n k)

theorem f₁_comp_f₂ : TopCat.ofHom (f₁.{u} s n k) ≫ TopCat.ofHom (f₂.{u} s n k) =
    TopCat.ofHom (SphereDegree.jMap.{u} s n k) := rfl

/-- **The relative CW structure of `j_{s,n,k}`**: one `(n + k)`-cell and one `(n + k + 1)`-cell. -/
def jRelCW : TopCat.RelativeCWComplex.{0} (TopCat.ofHom (SphereDegree.jMap.{u} s n k)) :=
  twoStepRelCW (n + k) (f₁_comp_f₂.{u} s n k) (attach₁.{u} s n k) (attach₂.{u} s n k)

/-- The cells attached at stage `n + k`: exactly one. -/
def jRelCWCells₁ : ((jRelCW.{u} s n k).attachCells (n + k) (not_isMax _)).ι ≃ Unit :=
  twoStepRelCWCellsEquiv₁ (n + k) _ _ _

/-- The cells attached at stage `n + k + 1`: exactly one. -/
def jRelCWCells₂ : ((jRelCW.{u} s n k).attachCells (n + k + 1) (not_isMax _)).ι ≃ Unit :=
  twoStepRelCWCellsEquiv₂ (n + k) _ _ _

theorem isEmpty_jRelCW_attachCells {m : ℕ} (h₁ : m ≠ n + k) (h₂ : m ≠ n + k + 1)
    (h : ¬ IsMax m) : IsEmpty ((jRelCW.{u} s n k).attachCells m h).ι :=
  isEmpty_twoStepRelCW_attachCells (n + k) _ _ _ h₁ h₂ h

theorem finite_jRelCW_attachCells (m : ℕ) (h : ¬ IsMax m) :
    Finite ((jRelCW.{u} s n k).attachCells m h).ι := by
  by_cases h₁ : m = n + k
  · subst h₁
    exact Finite.of_equiv Unit (jRelCWCells₁.{u} s n k).symm
  · by_cases h₂ : m = n + k + 1
    · subst h₂
      exact Finite.of_equiv Unit (jRelCWCells₂.{u} s n k).symm
    · have := isEmpty_jRelCW_attachCells.{u} s n k h₁ h₂ h
      exact Finite.of_injective (β := Unit) (fun x => isEmptyElim x) (fun x => isEmptyElim x)

/-- `j_{s,n,k}` has finitely many relative cells. -/
theorem finite_jRelCW_cells : Finite (jRelCW.{u} s n k).Cells :=
  finite_cells_of_bounded _ (n + k + 2)
    (fun _ h hm => isEmpty_jRelCW_attachCells.{u} s n k (by omega) (by omega) h)
    (finite_jRelCW_attachCells.{u} s n k)

end Cells

/-! ### The generators are finite relative CW cofibrations -/

open StableAdams.ArithmeticFractureSquare.Telescope in
/-- Every `j ∈ J` is a finite relative
CW complex (Mathlib's categorical `TopCat.RelativeCWComplex`) whose relative cells are one cell
of dimension `n + k` and one cell of dimension `n + k + 1`; in particular it is a closed
embedding with the homotopy extension property (into every universe). -/
theorem generator_relCW (S : Submonoid ℤ) (j : SphereDegree.JIdx S) :
    ∃ c : TopCat.RelativeCWComplex.{0} (TopCat.ofHom (SphereDegree.J.{u} S j)),
      Finite c.Cells ∧
      (∀ (m : ℕ) (hm : ¬ IsMax m), m ≠ j.n + j.k → m ≠ j.n + j.k + 1 →
        IsEmpty (c.attachCells m hm).ι) ∧
      Nonempty ((c.attachCells (j.n + j.k) (not_isMax _)).ι ≃ Unit) ∧
      Nonempty ((c.attachCells (j.n + j.k + 1) (not_isMax _)).ι ≃ Unit) :=
  ⟨jRelCW.{u} (j.s : ℤ) j.n j.k, finite_jRelCW_cells.{u} _ _ _,
    fun _ hm h₁ h₂ => isEmpty_jRelCW_attachCells.{u} _ _ _ h₁ h₂ hm,
    ⟨jRelCWCells₁.{u} _ _ _⟩, ⟨jRelCWCells₂.{u} _ _ _⟩⟩

open StableAdams.ArithmeticFractureSquare.Telescope in
/-- **Every `j ∈ J` is a cofibration**: a closed embedding with the homotopy extension property
(for homotopies into every universe), from its relative CW structure. -/
theorem generator_cofibration.{w} (S : Submonoid ℤ) (j : SphereDegree.JIdx S) :
    IsClosedEmbedding (SphereDegree.J.{u} S j) ∧ HasHEP.{w} (SphereDegree.J.{u} S j) :=
  ⟨CWCat.isClosedEmbedding (jRelCW.{u} (j.s : ℤ) j.n j.k),
    CWCat.hasHEP.{0, w} (jRelCW.{u} (j.s : ℤ) j.n j.k)⟩

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
