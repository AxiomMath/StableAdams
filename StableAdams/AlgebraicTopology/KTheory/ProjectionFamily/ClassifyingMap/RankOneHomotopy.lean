module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.OfProjectionFamily
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.LambdaRing.ExteriorPowerLineMul
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rank-one projection families with non-orthogonal values are homotopic

* **`sandwich`**: for a rank-one projection `P`, `P X P = tr(P X) • P` (the `2 × 2` minors of `P` vanish, `grass_minor`);
* `trace_mul_real`: `tr(P Q) = ‖Q P‖²_F` is a nonnegative real number;
* `Mt t P Q = ((1-t) + t Q) P` and `Rt t P Q = tr(Mt Mtᴴ)⁻¹ • Mt Mtᴴ`: for rank-one projections with `tr(P Q) ≠ 0`
  and `t ∈ [0, 1]`, `Mt ≠ 0` (`tr(P Mt) = (1-t) + t tr(PQ) > 0`) and `Rt` is a rank-one projection (`Rt_proj`) from
  `Rt 0 = P` to `Rt 1 = Q`;
* **`clsOf_homotopic_rankOne`**: two continuous rank-one projection families `p, q` at one stage with
  `tr(p x · q x) ≠ 0` everywhere have homotopic classifying maps.
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped unitInterval ComplexOrder

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ProjectionFamilyClassifyingMap

variable {N : ℕ}

theorem herm_of_proj {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsStarProjection P) : Pᴴ = P := by
  rw [← star_eq_conjTranspose]; exact hP.isSelfAdjoint.star_eq

/-- **`P X P = tr(P X) • P` for a rank-one projection.** -/
theorem sandwich (P : Grass 1 N) (X : Matrix (Fin N) (Fin N) ℂ) : P.1 * X * P.1 = trace (P.1 * X) • P.1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, trace, diag, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  have := LineLam.grass_minor P i l k j
  linear_combination X k l * this

theorem trace_one (P : Grass 1 N) : trace P.1 = 1 := by
  have h := rank_eq_trace P.2.1.isIdempotentElem
  rw [P.2.2] at h; rw [← h]; simp

/-- `tr(P Q)` is the squared Frobenius norm of `Q P`. -/
theorem trace_mul_real {P Q : Matrix (Fin N) (Fin N) ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    trace (P * Q) = ((∑ i, ∑ j, Complex.normSq ((Q * P) i j) : ℝ) : ℂ) := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hQQ : Q * Q = Q := hQ.isIdempotentElem.eq
  have e1 : (Q * P)ᴴ * (Q * P) = P * Q * P := by
    rw [conjTranspose_mul, herm_of_proj hP, herm_of_proj hQ, Matrix.mul_assoc, ← Matrix.mul_assoc Q Q P, hQQ,
      ← Matrix.mul_assoc]
  have e2 : trace (P * Q * P) = trace (P * Q) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hPP]
  rw [← e2, ← e1]
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.mul_conj, mul_comm]; rfl

/-! ### The path -/

/-- `((1-t) + t Q) P`. -/
def Mt (t : ℝ) (P Q : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (((1 - t : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + ((t : ℝ) : ℂ) • Q) * P

/-- The normalized projection onto the range of `Mt`. -/
def Rt (t : ℝ) (P Q : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (trace (Mt t P Q * (Mt t P Q)ᴴ))⁻¹ • (Mt t P Q * (Mt t P Q)ᴴ)

section Path

variable {P Q : Grass 1 N}

theorem Mt_mul_P (t : ℝ) : Mt t P.1 Q.1 * P.1 = Mt t P.1 Q.1 := by
  unfold Mt; rw [Matrix.mul_assoc, P.2.1.isIdempotentElem.eq]

theorem trace_P_Mt (t : ℝ) :
    trace (P.1 * Mt t P.1 Q.1) = ((1 - t : ℝ) : ℂ) + ((t : ℝ) : ℂ) * trace (P.1 * Q.1) := by
  have h : P.1 * Mt t P.1 Q.1 = trace (P.1 * (((1 - t : ℝ) : ℂ) • 1 + ((t : ℝ) : ℂ) • Q.1)) • P.1 := by
    unfold Mt; rw [← Matrix.mul_assoc, sandwich]
  rw [h, trace_smul, trace_one, smul_eq_mul, mul_one, Matrix.mul_add, trace_add, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_smul, trace_one, smul_eq_mul, smul_eq_mul, mul_one]

theorem Mt_ne_zero (h : trace (P.1 * Q.1) ≠ 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Mt t P.1 Q.1 ≠ 0 := by
  intro hM
  have e := trace_P_Mt (P := P) (Q := Q) t
  rw [hM, Matrix.mul_zero, trace_zero, trace_mul_real P.2.1 Q.2.1] at e
  set r : ℝ := ∑ i, ∑ j, Complex.normSq ((Q.1 * P.1) i j)
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hr : r ≠ 0 := fun h0 => h (by rw [trace_mul_real P.2.1 Q.2.1]; exact_mod_cast h0)
  have hpos : 0 < (1 - t) + t * r := by
    rcases eq_or_lt_of_le ht0 with h' | h'
    · rw [← h']; norm_num
    · nlinarith [lt_of_le_of_ne hr0 (Ne.symm hr)]
  have : (((1 - t) + t * r : ℝ) : ℂ) = 0 := by push_cast at e ⊢; linear_combination -e
  exact (ne_of_gt hpos) (by exact_mod_cast this)

theorem trace_MM_ne (h : trace (P.1 * Q.1) ≠ 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    trace (Mt t P.1 Q.1 * (Mt t P.1 Q.1)ᴴ) ≠ 0 := fun h0 =>
  Mt_ne_zero h ht0 ht1 (trace_mul_conjTranspose_self_eq_zero_iff.1 h0)

theorem MM_sq (t : ℝ) :
    Mt t P.1 Q.1 * (Mt t P.1 Q.1)ᴴ * (Mt t P.1 Q.1 * (Mt t P.1 Q.1)ᴴ) =
      trace (Mt t P.1 Q.1 * (Mt t P.1 Q.1)ᴴ) • (Mt t P.1 Q.1 * (Mt t P.1 Q.1)ᴴ) := by
  set M := Mt t P.1 Q.1
  have hMP : M * P.1 = M := Mt_mul_P t
  have hPM : P.1 * Mᴴ = Mᴴ := by
    have := congrArg conjTranspose hMP
    rwa [conjTranspose_mul, herm_of_proj P.2.1] at this
  have e : Mᴴ * M = P.1 * (Mᴴ * M) * P.1 := by
    calc Mᴴ * M = (P.1 * Mᴴ) * (M * P.1) := by rw [hPM, hMP]
      _ = P.1 * (Mᴴ * M) * P.1 := by simp only [Matrix.mul_assoc]
  have e2 : P.1 * (Mᴴ * M) = Mᴴ * M := by rw [← Matrix.mul_assoc, hPM]
  have hs : Mᴴ * M = trace (Mᴴ * M) • P.1 := by
    calc Mᴴ * M = P.1 * (Mᴴ * M) * P.1 := e
      _ = trace (P.1 * (Mᴴ * M)) • P.1 := sandwich P _
      _ = trace (Mᴴ * M) • P.1 := by rw [e2]
  calc M * Mᴴ * (M * Mᴴ) = M * (Mᴴ * M) * Mᴴ := by simp only [Matrix.mul_assoc]
    _ = trace (Mᴴ * M) • (M * P.1 * Mᴴ) := by
      conv_lhs => rw [hs]
      rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = trace (M * Mᴴ) • (M * Mᴴ) := by rw [hMP, trace_mul_comm]

theorem Rt_proj (h : trace (P.1 * Q.1) ≠ 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Rt t P.1 Q.1 ∈ Grass 1 N := by
  have hc := trace_MM_ne h ht0 ht1
  set M := Mt t P.1 Q.1
  have hstar : star (trace (M * Mᴴ)) = trace (M * Mᴴ) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have hidem : Rt t P.1 Q.1 * Rt t P.1 Q.1 = Rt t P.1 Q.1 := by
    unfold Rt
    rw [Matrix.smul_mul, Matrix.mul_smul, MM_sq, smul_smul, smul_smul]
    congr 1
    field_simp
  refine ⟨isStarProjection_iff'.mpr ⟨hidem, ?_⟩, ?_⟩
  · rw [star_eq_conjTranspose]
    unfold Rt
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_inv₀, hstar]
  · have hr := rank_eq_trace hidem
    have ht : trace (Rt t P.1 Q.1) = 1 := by
      unfold Rt; rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ hc]
    rw [ht] at hr
    exact_mod_cast hr

theorem Rt_zero : Rt 0 P.1 Q.1 = P.1 := by
  have hM : Mt 0 P.1 Q.1 = P.1 := by simp [Mt]
  unfold Rt
  rw [hM, herm_of_proj P.2.1, P.2.1.isIdempotentElem.eq, trace_one, inv_one, one_smul]

theorem Rt_one (h : trace (P.1 * Q.1) ≠ 0) : Rt 1 P.1 Q.1 = Q.1 := by
  have hM : Mt 1 P.1 Q.1 = Q.1 * P.1 := by simp [Mt]
  have hQPQ : Q.1 * P.1 * (Q.1 * P.1)ᴴ = trace (Q.1 * P.1) • Q.1 := by
    rw [conjTranspose_mul, herm_of_proj P.2.1, herm_of_proj Q.2.1, Matrix.mul_assoc, ← Matrix.mul_assoc P.1,
      P.2.1.isIdempotentElem.eq, ← Matrix.mul_assoc, sandwich]
  have hne : trace (Q.1 * P.1) ≠ 0 := by rwa [trace_mul_comm]
  unfold Rt
  rw [hM, hQPQ, trace_smul, trace_one, smul_eq_mul, mul_one, smul_smul, inv_mul_cancel₀ hne, one_smul]

end Path

/-! ### The homotopy -/

section Fam

variable {X : Type} [TopologicalSpace X] {p q : ProjectionFamily X (Fin N)}

/-- The rank-one path family on `I × X`. -/
def rank1Fam (hp : ∀ x, (p x).rank = 1) (hq : ∀ x, (q x).rank = 1) (h : ∀ x, trace (p x * q x) ≠ 0) :
    ProjectionFamily (I × X) (Fin N) where
  toFun z := Rt z.1 (p z.2) (q z.2)
  continuous_toFun := by
    have ht : Continuous fun z : I × X => ((z.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have ht' : Continuous fun z : I × X => (((1 - z.1 : ℝ) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
    have hp' : Continuous fun z : I × X => p z.2 := p.continuous.comp continuous_snd
    have hq' : Continuous fun z : I × X => q z.2 := q.continuous.comp continuous_snd
    have hM : Continuous fun z : I × X => Mt z.1 (p z.2) (q z.2) :=
      ((ht'.smul continuous_const).add (ht.smul hq')).matrix_mul hp'
    have hMM : Continuous fun z : I × X => Mt z.1 (p z.2) (q z.2) * (Mt z.1 (p z.2) (q z.2))ᴴ :=
      hM.matrix_mul hM.matrix_conjTranspose
    have hc : Continuous fun z : I × X => trace (Mt z.1 (p z.2) (q z.2) * (Mt z.1 (p z.2) (q z.2))ᴴ) :=
      hMM.matrix_trace
    exact (hc.inv₀ fun z => trace_MM_ne (P := ⟨p z.2, p.isStarProjection z.2, hp z.2⟩)
      (Q := ⟨q z.2, q.isStarProjection z.2, hq z.2⟩) (h z.2) z.1.2.1 z.1.2.2).smul hMM
  isProjection z := (Rt_proj (P := ⟨p z.2, p.isStarProjection z.2, hp z.2⟩)
    (Q := ⟨q z.2, q.isStarProjection z.2, hq z.2⟩) (h z.2) z.1.2.1 z.1.2.2).1

/-- **Rank-one families with non-orthogonal values have homotopic classifying maps.** -/
theorem clsOf_homotopic_rankOne (hp : ∀ x, (p x).rank = 1) (hq : ∀ x, (q x).rank = 1)
    (h : ∀ x, trace (p x * q x) ≠ 0) : (clsOf p).Homotopic (clsOf q) :=
  ⟨⟨⟨fun z => clsOf (rank1Fam hp hq h) z, (clsOf (rank1Fam hp hq h)).continuous⟩,
    fun x => by
      change msOf ⟨Rt ((0 : I) : ℝ) (p x) (q x), _⟩ = msOf ⟨p x, _⟩
      refine msOf_congr ?_
      show Rt ((0 : I) : ℝ) (p x) (q x) = p x
      rw [Set.Icc.coe_zero]
      exact Rt_zero (P := ⟨p x, p.isStarProjection x, hp x⟩) (Q := ⟨q x, q.isStarProjection x, hq x⟩),
    fun x => by
      change msOf ⟨Rt ((1 : I) : ℝ) (p x) (q x), _⟩ = msOf ⟨q x, _⟩
      refine msOf_congr ?_
      show Rt ((1 : I) : ℝ) (p x) (q x) = q x
      rw [Set.Icc.coe_one]
      exact Rt_one (P := ⟨p x, p.isStarProjection x, hp x⟩) (Q := ⟨q x, q.isStarProjection x, hq x⟩) (h x)⟩⟩

end Fam

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ProjectionFamilyClassifyingMap
