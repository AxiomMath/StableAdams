module

public import StableAdams.Topology.Grassmannian.Schubert.LinearAlgebra
public import StableAdams.Topology.CWComplex.Classical.CellSystem
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import StableAdams.Analysis.InnerProductSpace.EuclideanDimension
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Framed Schubert cells of the projection Grassmannians

Cells of `KGeom.Grass n N` are indexed recursively by `SCell n N`:
`SCell 0 N = Unit`, `SCell (n+1) 0 = ∅`, `SCell (n+1) (N+1) = SCell (n+1) N ⊕ SCell n N`.

* an *old* cell `inl c` has characteristic map `AA ∘ φ_c` (the matrices of `KGeom.aG`);
* a *new* cell `inr c` over `c ∈ SCell n N` has dimension `dim c + 2(N - n)` and map
  `(x₁, x₂) ↦ diag(φ_c x₁, 0) + v v*`, `v = (K_c(x₁) y, √(1 - ‖y‖²))`, where `y` is the point of the
  closed unit disk of `ℂ^{N-n}` over `x₂` and `K_c` is a continuous frame of `(range φ_c)^⊥`.

Each cell carries the frame `K_c` with `K_cᴴ K_c = 1` and `φ_c + K_c K_cᴴ = 1` (`frame_cell`).
-/

noncomputable section

open Matrix Metric Set StableAdams.ConnectiveComplexKTheory.KGeom
open scoped ComplexOrder

namespace StableAdams.SectionedFibrationClassification.Schubert

local notation "Mat" N => Matrix (Fin N) (Fin N) ℂ

/-! ### The disk coordinates -/

/-- The point of the closed unit disk of `ℂᵏ` over a point of the sup-norm cube of `ℝ^{2k}`. -/
def ballC (k : ℕ) : (Fin (2 * k) → ℝ) ≃ₜ EuclideanSpace ℂ (Fin k) :=
  (TauCeti.complexEuclideanRealCoords (i := k) rfl).unitBallHomeomorph.symm

/-- Its coordinates. -/
def yv {k : ℕ} (x : Fin (2 * k) → ℝ) : Fin k → ℂ := fun j => (ballC k x) j

/-- `√(1 - ‖y‖²)`. -/
def sv {k : ℕ} (x : Fin (2 * k) → ℝ) : ℝ := Real.sqrt (1 - ‖ballC k x‖ ^ 2)

theorem norm_ballC_le {k : ℕ} {x : Fin (2 * k) → ℝ} : ‖ballC k x‖ ≤ 1 ↔ x ∈ closedBall 0 1 := by
  rw [mem_closedBall_zero_iff]
  exact ContinuousLinearEquiv.norm_unitBallHomeomorph_symm_le_one_iff _

theorem norm_ballC_lt {k : ℕ} {x : Fin (2 * k) → ℝ} : ‖ballC k x‖ < 1 ↔ x ∈ ball 0 1 := by
  rw [mem_ball_zero_iff]
  exact ContinuousLinearEquiv.norm_unitBallHomeomorph_symm_lt_one_iff _

theorem dot_yv {k : ℕ} (x : Fin (2 * k) → ℝ) : star (yv x) ⬝ᵥ yv x = ((‖ballC k x‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  rfl

theorem sv_nonneg {k : ℕ} (x : Fin (2 * k) → ℝ) : 0 ≤ sv x := Real.sqrt_nonneg _

theorem sv_sq {k : ℕ} {x : Fin (2 * k) → ℝ} (hx : x ∈ closedBall 0 1) :
    sv x ^ 2 = 1 - ‖ballC k x‖ ^ 2 := by
  have := norm_ballC_le.2 hx
  rw [sv, Real.sq_sqrt (by nlinarith [norm_nonneg (ballC k x)])]

theorem dot_yv_sv {k : ℕ} {x : Fin (2 * k) → ℝ} (hx : x ∈ closedBall 0 1) :
    star (yv x) ⬝ᵥ yv x = ((1 - sv x ^ 2 : ℝ) : ℂ) := by
  rw [dot_yv, sv_sq hx]; ring_nf

theorem sv_pos {k : ℕ} {x : Fin (2 * k) → ℝ} (hx : x ∈ ball 0 1) : 0 < sv x := by
  have := norm_ballC_lt.2 hx
  exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg (ballC k x)])

theorem sv_eq_zero {k : ℕ} {x : Fin (2 * k) → ℝ} (hx : x ∈ closedBall 0 1) (hb : x ∉ ball 0 1) :
    sv x = 0 := by
  have h1 := norm_ballC_le.2 hx
  have h2 : ¬ ‖ballC k x‖ < 1 := fun h => hb (norm_ballC_lt.1 h)
  have : ‖ballC k x‖ = 1 := le_antisymm h1 (not_lt.1 h2)
  rw [sv, this]; simp

theorem continuous_yv {k : ℕ} : Continuous (yv : (Fin (2 * k) → ℝ) → _) :=
  continuous_pi fun j => (PiLp.continuous_apply _ _ j).comp (ballC k).continuous

theorem continuous_sv {k : ℕ} : Continuous (sv : (Fin (2 * k) → ℝ) → ℝ) :=
  Real.continuous_sqrt.comp (continuous_const.sub ((ballC k).continuous.norm.pow 2))

theorem yv_injective {k : ℕ} : Function.Injective (yv : (Fin (2 * k) → ℝ) → _) := fun x x' h => by
  apply (ballC k).injective
  ext j
  exact congrFun h j

/-! ### The cell index types -/

/-- **The Schubert cells of `Grass n N`.** -/
@[reducible] def SCell : ℕ → ℕ → Type
  | 0, _ => Unit
  | _ + 1, 0 => Empty
  | n + 1, N + 1 => SCell (n + 1) N ⊕ SCell n N

theorem finite_SCell : (n N : ℕ) → Finite (SCell n N)
  | 0, 0 => inferInstanceAs (Finite Unit)
  | 0, _ + 1 => inferInstanceAs (Finite Unit)
  | _ + 1, 0 => inferInstanceAs (Finite Empty)
  | n + 1, N + 1 =>
    have := finite_SCell (n + 1) N
    have := finite_SCell n N
    inferInstanceAs (Finite (SCell (n + 1) N ⊕ SCell n N))

instance (n N : ℕ) : Finite (SCell n N) := finite_SCell n N

theorem le_of_cell : (n N : ℕ) → SCell n N → n ≤ N
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, c => (c : Empty).elim
  | n + 1, N + 1, Sum.inl c => by have := le_of_cell (n + 1) N c; omega
  | n + 1, N + 1, Sum.inr c => by have := le_of_cell n N c; omega

/-- The real dimension of a cell. -/
def dim : (n N : ℕ) → SCell n N → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, c => (c : Empty).elim
  | n + 1, N + 1, Sum.inl c => dim (n + 1) N c
  | n + 1, N + 1, Sum.inr c => dim n N c + 2 * (N - n)

theorem dim_inl (n N : ℕ) (c : SCell (n + 1) N) :
    dim (n + 1) (N + 1) (Sum.inl c) = dim (n + 1) N c := rfl

theorem dim_inr (n N : ℕ) (c : SCell n N) :
    dim (n + 1) (N + 1) (Sum.inr c) = dim n N c + 2 * (N - n) := rfl

/-! ### Characteristic maps and frames -/

theorem colEq₁ {n N : ℕ} (h : n + 1 ≤ N) : N - (n + 1) + 1 = N + 1 - (n + 1) := by omega

theorem colEq₂ (n N : ℕ) : N - n = N + 1 - (n + 1) := by omega

/-- The first block of coordinates of a new cell. -/
abbrev xf {n N : ℕ} (c : SCell n N) (x : Fin (dim n N c + 2 * (N - n)) → ℝ) : Fin (dim n N c) → ℝ :=
  fstC x

/-- The disk block of coordinates of a new cell. -/
abbrev xs {n N : ℕ} (c : SCell n N) (x : Fin (dim n N c + 2 * (N - n)) → ℝ) : Fin (2 * (N - n)) → ℝ :=
  sndC x

/-- **The characteristic map and frame of a cell**, `x ↦ (φ_c x, K_c x)`. -/
def cellK : (n N : ℕ) → (c : SCell n N) → (Fin (dim n N c) → ℝ) →
    (Mat N) × Matrix (Fin N) (Fin (N - n)) ℂ
  | 0, N, _ => fun _ => (0, castC (Nat.sub_zero N).symm 1)
  | _ + 1, 0, c => (c : Empty).elim
  | n + 1, N + 1, Sum.inl c => fun x =>
      (AA (cellK (n + 1) N c x).1, castC (colEq₁ (le_of_cell _ _ c)) (blk (cellK (n + 1) N c x).2))
  | n + 1, N + 1, Sum.inr c => fun x =>
      (AA (cellK n N c (xf c x)).1 +
          outer (vsnoc ((cellK n N c (xf c x)).2 *ᵥ yv (xs c x)) (sv (xs c x) : ℂ)),
        castC (colEq₂ n N) (blk (cellK n N c (xf c x)).2 * Rm (yv (xs c x)) (sv (xs c x))))

/-- The characteristic map of a cell. -/
def phiC (n N : ℕ) (c : SCell n N) (x : Fin (dim n N c) → ℝ) : Mat N := (cellK n N c x).1

/-- The frame of the orthogonal complement. -/
def frC (n N : ℕ) (c : SCell n N) (x : Fin (dim n N c) → ℝ) : Matrix (Fin N) (Fin (N - n)) ℂ :=
  (cellK n N c x).2

theorem cellK_zero (N : ℕ) (c : SCell 0 N) (x) :
    cellK 0 N c x = (0, castC (Nat.sub_zero N).symm 1) := by
  cases N <;> rfl

theorem phiC_zero (N : ℕ) (c : SCell 0 N) (x) : phiC 0 N c x = 0 := by
  rw [phiC, cellK_zero]

theorem phiC_inl (n N : ℕ) (c : SCell (n + 1) N) (x : Fin (dim (n + 1) (N + 1) (Sum.inl c)) → ℝ) :
    phiC (n + 1) (N + 1) (Sum.inl c) x = AA (phiC (n + 1) N c x) := rfl

theorem phiC_inr (n N : ℕ) (c : SCell n N) (x : Fin (dim (n + 1) (N + 1) (Sum.inr c)) → ℝ) :
    phiC (n + 1) (N + 1) (Sum.inr c) x =
      AA (phiC n N c (xf c x)) + outer (vsnoc (frC n N c (xf c x) *ᵥ yv (xs c x)) (sv (xs c x) : ℂ)) :=
  rfl

theorem frC_inl (n N : ℕ) (c : SCell (n + 1) N) (x : Fin (dim (n + 1) (N + 1) (Sum.inl c)) → ℝ) :
    frC (n + 1) (N + 1) (Sum.inl c) x = castC (colEq₁ (le_of_cell _ _ c)) (blk (frC (n + 1) N c x)) :=
  rfl

theorem frC_inr (n N : ℕ) (c : SCell n N) (x : Fin (dim (n + 1) (N + 1) (Sum.inr c)) → ℝ) :
    frC (n + 1) (N + 1) (Sum.inr c) x =
      castC (colEq₂ n N) (blk (frC n N c (xf c x)) * Rm (yv (xs c x)) (sv (xs c x))) := rfl

/-- **The frame identities** `Kᴴ K = 1`, `φ + K Kᴴ = 1` on the closed cube. -/
theorem frame_cell : (n N : ℕ) → (c : SCell n N) → ∀ x ∈ closedBall (0 : Fin (dim n N c) → ℝ) 1,
    (frC n N c x)ᴴ * frC n N c x = 1 ∧ phiC n N c x + frC n N c x * (frC n N c x)ᴴ = 1
  | 0, N, c, x, _ => by
    rw [frC, phiC, cellK_zero]
    dsimp only
    refine ⟨(castC_conj_mul (Nat.sub_zero N).symm (1 : Matrix (Fin N) (Fin N) ℂ)).2 (by simp), ?_⟩
    rw [castC_mul_conj]; simp
  | _ + 1, 0, c, _, _ => (c : Empty).elim
  | n + 1, N + 1, Sum.inl c, x, hx => by
    obtain ⟨h1, h2⟩ := frame_cell (n + 1) N c x hx
    rw [frC_inl, phiC_inl, castC_conj_mul, castC_mul_conj, blk_conjTranspose, blk_mul, blk_mul, h1,
      blk_one, AA_add_blk, h2, blk_one]
    exact ⟨rfl, rfl⟩
  | n + 1, N + 1, Sum.inr c, x, hx => by
    have hx1 := (mem_closedBall_iff_fst_snd.1 hx).1
    have hx2 := (mem_closedBall_iff_fst_snd.1 hx).2
    obtain ⟨h1, h2⟩ := frame_cell n N c (xf c x) hx1
    have hs := sv_nonneg (xs c x)
    have hy := dot_yv_sv hx2
    rw [frC_inr, phiC_inr, castC_conj_mul, castC_mul_conj]
    generalize frC n N c (xf c x) = K at h1 h2 ⊢
    generalize yv (xs c x) = y at hy ⊢
    generalize sv (xs c x) = s at hs hy ⊢
    generalize phiC n N c (xf c x) = B at h2 ⊢
    refine ⟨?_, ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (blk K)ᴴ, blk_conjTranspose,
        blk_mul, h1, blk_one, Matrix.one_mul]
      exact Rm_frame hs hy
    · have e : (blk K * Rm y s) * (blk K * Rm y s)ᴴ = blk (K * Kᴴ) - outer (vsnoc (K *ᵥ y) (s : ℂ)) := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Rm y s), Rm_mul_conj hs hy,
          Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc (blk K) (outer _),
          conj_outer, blk_mulVec_vsnoc, blk_conjTranspose, blk_mul]
      rw [e]
      have : AA B + outer (vsnoc (K *ᵥ y) (s : ℂ)) +
          (blk (K * Kᴴ) - outer (vsnoc (K *ᵥ y) (s : ℂ))) = AA B + blk (K * Kᴴ) := by
        abel
      rw [this, AA_add_blk, h2, blk_one]

/-- **The characteristic maps land in the actual Grassmannian.** -/
theorem phiC_mem {n N : ℕ} (c : SCell n N) {x : Fin (dim n N c) → ℝ} (hx : x ∈ closedBall 0 1) :
    phiC n N c x ∈ Grass n N :=
  mem_grass_of_frame (frame_cell n N c x hx).1 (frame_cell n N c x hx).2
    (by have := le_of_cell n N c; omega)

/-- **The characteristic maps and frames are continuous.** -/
theorem continuous_cellK : (n N : ℕ) → (c : SCell n N) → Continuous (cellK n N c)
  | 0, N, c => by cases N <;> exact continuous_const
  | _ + 1, 0, c => (c : Empty).elim
  | n + 1, N + 1, Sum.inl c => by
    have h := continuous_cellK (n + 1) N c
    exact ((continuous_appRow.comp continuous_appCol).comp (continuous_fst.comp h)).prodMk
      ((continuous_castC _).comp (continuous_blk.comp (continuous_snd.comp h)))
  | n + 1, N + 1, Sum.inr c => by
    change Continuous fun x : Fin (dim n N c + 2 * (N - n)) → ℝ => cellK (n + 1) (N + 1) (Sum.inr c) x
    have h := (continuous_cellK n N c).comp (continuous_fstC (a := dim n N c) (b := 2 * (N - n)))
    have hK : Continuous fun x : Fin (dim n N c + 2 * (N - n)) → ℝ => (cellK n N c (fstC x)).2 :=
      continuous_snd.comp h
    have hy : Continuous fun x : Fin (dim n N c + 2 * (N - n)) → ℝ => yv (sndC x) :=
      continuous_yv.comp continuous_sndC
    have hs : Continuous fun x : Fin (dim n N c + 2 * (N - n)) → ℝ => sv (sndC x) :=
      continuous_sv.comp continuous_sndC
    have hv : Continuous fun x : Fin (dim n N c + 2 * (N - n)) → ℝ =>
        vsnoc ((cellK n N c (fstC x)).2 *ᵥ yv (sndC x)) (sv (sndC x) : ℂ) := by
      refine continuous_pi fun i => ?_
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [vsnoc_last]
        exact Complex.continuous_ofReal.comp hs
      · simp only [vsnoc_castSucc]
        exact (continuous_apply i).comp (hK.matrix_mulVec hy)
    have ho : Continuous fun x : Fin (dim n N c + 2 * (N - n)) → ℝ =>
        outer (vsnoc ((cellK n N c (fstC x)).2 *ᵥ yv (sndC x)) (sv (sndC x) : ℂ)) :=
      hv.matrix_vecMulVec hv.star
    have hR : Continuous fun x : Fin (dim n N c + 2 * (N - n)) → ℝ =>
        Rm (yv (sndC x)) (sv (sndC x)) := by
      have hc : Continuous fun x : Fin (dim n N c + 2 * (N - n)) → ℝ =>
          (((1 + sv (sndC x) : ℝ)) : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_const.add hs)
      have hinv : Continuous fun x : Fin (dim n N c + 2 * (N - n)) → ℝ =>
          (((1 + sv (sndC x) : ℝ)) : ℂ)⁻¹ :=
        hc.inv₀ fun x => Complex.ofReal_ne_zero.2 (by have := sv_nonneg (sndC x); linarith)
      refine continuous_pi fun i => continuous_pi fun j => ?_
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Rm, Matrix.of_apply, Fin.lastCases_last]
        exact ((continuous_apply j).comp hy).star.neg
      · simp only [Rm, Rtop, of_apply, Fin.lastCases_castSucc, Matrix.sub_apply, Matrix.smul_apply,
          outer, vecMulVec_apply, smul_eq_mul]
        exact continuous_const.sub (hinv.mul (((continuous_apply i).comp hy).mul
          ((continuous_apply j).comp hy).star))
    exact (((continuous_appRow.comp continuous_appCol).comp (continuous_fst.comp h)).add ho).prodMk
      ((continuous_castC (colEq₂ n N)).comp ((continuous_blk.comp hK).matrix_mul hR))

theorem continuous_phiC (n N : ℕ) (c : SCell n N) : Continuous (phiC n N c) :=
  continuous_fst.comp (continuous_cellK n N c)

end StableAdams.SectionedFibrationClassification.Schubert
