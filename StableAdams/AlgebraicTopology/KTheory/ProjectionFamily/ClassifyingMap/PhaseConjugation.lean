module

public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.LocallyConstantRank
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Diagonal phase conjugations are homotopic to the identity

* `isoConj_mem`: conjugating a rank-`k` projection by a (rectangular) isometry `U` (`Uᴴ U = 1`) gives a rank-`k`
  projection (the argument of `dblGrass_mem`, for an arbitrary isometry);
* for a flip set `fl : ℕ → Bool`, the diagonal unitary path `D_t = diag(e^{iπt [fl a]})` (`phC`, `phMat`), the stage
  maps `phGrass`, the padded formula `phFun`, the maps `phG t` on `G∞(k)`, continuous in `(t, P)`;
* `phHtp : id ≃ sgG`, whose end conjugates by the sign `sg fl a = ±1` (`sgG_val`);
* **`homotopic_phase`**: a classifying map is homotopic to its sign conjugate.
-/

noncomputable section

open Matrix Function Topology StableAdams.ConnectiveComplexKTheory.KGeom
open scoped unitInterval

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

/-- **Conjugation by an isometry preserves rank-`k` projections.** -/
theorem isoConj_mem {k M N : ℕ} (U : Matrix (Fin M) (Fin N) ℂ) (hu : Uᴴ * U = 1) (P : Grass k N) :
    U * P.1 * Uᴴ ∈ Grass k M := by
  have hP := P.2.1
  have hps : P.1ᴴ = P.1 := by rw [← star_eq_conjTranspose]; exact hP.isSelfAdjoint.star_eq
  refine ⟨isStarProjection_iff'.mpr ⟨?_, ?_⟩, ?_⟩
  · change U * P.1 * Uᴴ * (U * P.1 * Uᴴ) = U * P.1 * Uᴴ
    calc U * P.1 * Uᴴ * (U * P.1 * Uᴴ) = U * P.1 * (Uᴴ * U) * P.1 * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (P.1 * P.1) * Uᴴ := by rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * P.1 * Uᴴ := by rw [hP.isIdempotentElem.eq]
  · rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hps,
      Matrix.mul_assoc]
  · have hr : P.1.rank = k := P.2.2
    have hback : Uᴴ * (U * P.1 * Uᴴ) * U = P.1 := by
      calc Uᴴ * (U * P.1 * Uᴴ) * U = (Uᴴ * U) * P.1 * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = P.1 := by rw [hu, Matrix.one_mul, Matrix.mul_one]
    refine le_antisymm ?_ ?_
    · calc (U * P.1 * Uᴴ).rank ≤ P.1.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
        _ = k := hr
    · calc k = P.1.rank := hr.symm
        _ = (Uᴴ * (U * P.1 * Uᴴ) * U).rank := by rw [hback]
        _ ≤ (U * P.1 * Uᴴ).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

variable (fl : ℕ → Bool)

/-- The phase path at a coordinate. -/
def phC (t : ℝ) (a : ℕ) : ℂ := if fl a then Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) else 1

theorem star_phC_mul (t : ℝ) (a : ℕ) : star (phC fl t a) * phC fl t a = 1 := by
  unfold phC
  split_ifs
  · rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal, map_mul]
  · simp

theorem continuous_phC (a : ℕ) : Continuous fun t : ℝ => phC fl t a := by
  unfold phC
  split_ifs
  · exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
      continuous_const)
  · exact continuous_const

theorem phC_zero (a : ℕ) : phC fl 0 a = 1 := by simp [phC]

/-- The sign at the end of the path. -/
def sg (a : ℕ) : ℂ := if fl a then -1 else 1

theorem phC_one (a : ℕ) : phC fl 1 a = sg fl a := by
  simp [phC, sg, Complex.exp_pi_mul_I]

theorem star_sg (a : ℕ) : star (sg fl a) = sg fl a := by unfold sg; split_ifs <;> simp

/-- The diagonal unitary path on a stage. -/
def phMat (t : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := diagonal fun a => phC fl t a

theorem phMat_isometry (t : ℝ) (N : ℕ) : (phMat fl t N)ᴴ * phMat fl t N = 1 := by
  rw [phMat, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext a b
  simp only [diagonal_apply, Matrix.one_apply, Pi.star_apply]
  split_ifs with h
  · subst h; exact star_phC_mul fl t _
  · rfl

/-- The phase conjugation on a stage. -/
def phGrass {k N : ℕ} (t : ℝ) (P : Grass k N) : Grass k N :=
  ⟨phMat fl t N * P.1 * (phMat fl t N)ᴴ, isoConj_mem _ (phMat_isometry fl t N) P⟩

/-- The padded formula. -/
def phFun (t : ℝ) (A : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ := phC fl t i * A i j * star (phC fl t j)

theorem padG_phGrass {k N : ℕ} (t : ℝ) (P : Grass k N) :
    padG k N (phGrass fl t P) = phFun fl t (padG k N P) := by
  funext i j
  by_cases hi : i < N <;> by_cases hj : j < N
  · have h1 : padG k N (phGrass fl t P) i j = (phMat fl t N * P.1 * (phMat fl t N)ᴴ) ⟨i, hi⟩ ⟨j, hj⟩ := by
      simp [padG, hi, hj, phGrass]
    have h2 : padG k N P i j = P.1 ⟨i, hi⟩ ⟨j, hj⟩ := by simp [padG, hi, hj]
    rw [h1, phFun, h2, phMat, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    rfl
  · simp [padG, phFun, hi, hj]
  · simp [padG, phFun, hi]
  · simp [padG, phFun, hi]

theorem continuous_phGrass {k N : ℕ} : Continuous fun p : ℝ × Grass k N => phGrass fl p.1 p.2 := by
  have hD : Continuous fun t : ℝ => phMat fl t N :=
    continuous_pi fun a => continuous_pi fun b => by
      unfold phMat; simp only [diagonal_apply]
      split_ifs
      · subst_vars; exact continuous_phC fl _
      · exact continuous_const
  exact Continuous.subtype_mk (((hD.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)).matrix_mul (hD.comp continuous_fst).matrix_conjTranspose) _

/-- **The phase conjugation on `G∞(k)`.** -/
def phG {k : ℕ} (t : ℝ) (P : Ginf k) : Ginf k :=
  ⟨phFun fl t P.1, by
    obtain ⟨N, P', h⟩ := P.2
    exact ⟨N, phGrass fl t P', by rw [padG_phGrass, h]⟩⟩

theorem phG_stg {k N : ℕ} (t : ℝ) (P : Grass k N) : phG fl t (stgG k N P) = stgG k N (phGrass fl t P) :=
  Subtype.ext (padG_phGrass fl t P).symm

theorem continuous_phG {k : ℕ} : Continuous fun p : I × Ginf k => phG fl (p.1 : ℝ) p.2 :=
  Union.continuous_of_stg_prod _ fun N => by
    have e : (fun p : I × Grass k N => phG fl (p.1 : ℝ) (stgG k N p.2)) =
        stgG k N ∘ (fun p : ℝ × Grass k N => phGrass fl p.1 p.2) ∘
          (fun p : I × Grass k N => ((p.1 : ℝ), p.2)) := funext fun p => phG_stg fl _ _
    rw [e]
    exact (Union.continuous_stg (X := fun N => ↥(Grass k N)) (padG k) N).comp
      ((continuous_phGrass fl).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))

theorem phG_zero {k : ℕ} (P : Ginf k) : phG fl 0 P = P :=
  Subtype.ext (funext fun i => funext fun j => by simp [phG, phFun, phC_zero])

/-- The sign conjugation on `G∞(k)`. -/
def sgG (k : ℕ) : C(Ginf k, Ginf k) :=
  ⟨phG fl 1, ((continuous_phG fl (k := k)).comp (f := fun P : Ginf k => ((1 : I), P))
    ((continuous_const (y := (1 : I))).prodMk continuous_id)).congr fun P => by
      show phG fl ((1 : I) : ℝ) P = phG fl 1 P
      rw [Set.Icc.coe_one]⟩

theorem sgG_val {k : ℕ} (P : Ginf k) (i j : ℕ) : (sgG fl k P).1 i j = sg fl i * P.1 i j * sg fl j := by
  change phC fl 1 i * P.1 i j * star (phC fl 1 j) = _
  rw [phC_one, phC_one, star_sg]

/-- **The phase homotopy** `id ≃ sgG`. -/
def phHtp (k : ℕ) : (ContinuousMap.id (Ginf k)).Homotopy (sgG fl k) where
  toFun p := phG fl (p.1 : ℝ) p.2
  continuous_toFun := continuous_phG fl
  map_zero_left P := by
    show phG fl ((0 : I) : ℝ) P = P
    rw [Set.Icc.coe_zero]; exact phG_zero fl P
  map_one_left P := by
    show phG fl ((1 : I) : ℝ) P = phG fl 1 P
    rw [Set.Icc.coe_one]

/-- **A classifying map is homotopic to its sign conjugate.** -/
theorem homotopic_phase {X : Type} [TopologicalSpace X] [CompactSpace X] (f : C(X, MS)) :
    f.Homotopic ((sigM fun n => sgG fl n).comp f) :=
  htp_id (liftHtp fun n => phHtp fl n) f

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
