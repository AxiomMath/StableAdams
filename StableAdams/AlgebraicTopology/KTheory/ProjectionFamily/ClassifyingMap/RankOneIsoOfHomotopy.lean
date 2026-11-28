module

public import StableAdams.Topology.Grassmannian.Finite
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Basic
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.RankOneHomotopy
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopic rank-one projection families are Murray–von Neumann isomorphic

Over a compact metric space `X`:

* `isoClose`: two rank-one projection families `p, q` at one stage with `tr(p x · q x) ≠ 0` are isomorphic through
  the partial isometries `V = tr(PQ)^{-1/2} · Q P` (`Vᴴ V = P`, `V Vᴴ = Q`, by `sandwich`);
* **`iso_of_rankOne_path`**: a continuous rank-one projection family on `X × I` gives a `ProjectionIso` between its
  two ends (uniform continuity of `(x, s, t) ↦ tr(P_s(x) P_t(x))` on the compact `X × I × I`, then a finite chain of
  close slices).
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped unitInterval ComplexOrder

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ProjectionFamilyClassifyingMap

variable {N : ℕ}

/-- The real number `tr(P Q) = ‖Q P‖²`. -/
def trR (P Q : Matrix (Fin N) (Fin N) ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq ((Q * P) i j)

theorem trR_nonneg (P Q : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ trR P Q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem continuous_trR {X : Type} [TopologicalSpace X] {f g : X → Matrix (Fin N) (Fin N) ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => trR (f x) (g x) := by
  unfold trR
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact Complex.continuous_normSq.comp ((hg.matrix_mul hf).matrix_elem i j)

/-- The partial isometry `tr(PQ)^{-1/2} · Q P`. -/
def pisoM (P Q : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (((Real.sqrt (trR P Q))⁻¹ : ℝ) : ℂ) • (Q * P)

theorem piso_adj_mul (P Q : Grass 1 N) (h : trace (P.1 * Q.1) ≠ 0) :
    (pisoM P.1 Q.1)ᴴ * pisoM P.1 Q.1 = P.1 := by
  have hr : trace (P.1 * Q.1) = ((trR P.1 Q.1 : ℝ) : ℂ) := trace_mul_real P.2.1 Q.2.1
  have hpos : 0 < trR P.1 Q.1 := lt_of_le_of_ne (trR_nonneg _ _) (fun h0 => h (by rw [hr, ← h0]; simp))
  have hs : ((Real.sqrt (trR P.1 Q.1))⁻¹ : ℝ) * ((Real.sqrt (trR P.1 Q.1))⁻¹ : ℝ) = (trR P.1 Q.1)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  have e : (Q.1 * P.1)ᴴ * (Q.1 * P.1) = trace (P.1 * Q.1) • P.1 := by
    rw [conjTranspose_mul, herm_of_proj P.2.1, herm_of_proj Q.2.1, Matrix.mul_assoc, ← Matrix.mul_assoc Q.1 Q.1,
      Q.2.1.isIdempotentElem.eq, ← Matrix.mul_assoc, sandwich]
  unfold pisoM
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e, smul_smul, Complex.star_def,
    Complex.conj_ofReal, hr, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hs, inv_mul_cancel₀ hpos.ne',
    Complex.ofReal_one, one_smul]

theorem piso_mul_adj (P Q : Grass 1 N) (h : trace (P.1 * Q.1) ≠ 0) :
    pisoM P.1 Q.1 * (pisoM P.1 Q.1)ᴴ = Q.1 := by
  have hr : trace (P.1 * Q.1) = ((trR P.1 Q.1 : ℝ) : ℂ) := trace_mul_real P.2.1 Q.2.1
  have hpos : 0 < trR P.1 Q.1 := lt_of_le_of_ne (trR_nonneg _ _) (fun h0 => h (by rw [hr, ← h0]; simp))
  have hs : ((Real.sqrt (trR P.1 Q.1))⁻¹ : ℝ) * ((Real.sqrt (trR P.1 Q.1))⁻¹ : ℝ) = (trR P.1 Q.1)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  have e : (Q.1 * P.1) * (Q.1 * P.1)ᴴ = trace (P.1 * Q.1) • Q.1 := by
    rw [conjTranspose_mul, herm_of_proj P.2.1, herm_of_proj Q.2.1, Matrix.mul_assoc, ← Matrix.mul_assoc P.1 P.1,
      P.2.1.isIdempotentElem.eq, ← Matrix.mul_assoc, sandwich, trace_mul_comm]
  unfold pisoM
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e, smul_smul, Complex.star_def,
    Complex.conj_ofReal, hr, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hs, inv_mul_cancel₀ hpos.ne',
    Complex.ofReal_one, one_smul]

variable {X : Type} [TopologicalSpace X]

/-- **Close rank-one families are isomorphic.** -/
def isoClose (p q : ProjectionFamily X (Fin N)) (hp : ∀ x, (p x).rank = 1) (hq : ∀ x, (q x).rank = 1)
    (h : ∀ x, trace (p x * q x) ≠ 0) : ProjectionIso p q where
  hom x := pisoM (p x) (q x)
  continuous_hom := by
    have hr := continuous_trR p.continuous q.continuous
    have hpos : ∀ x, 0 < trR (p x) (q x) := fun x =>
      lt_of_le_of_ne (trR_nonneg _ _) (fun h0 => h x (by
        rw [show trace (p x * q x) = ((trR (p x) (q x) : ℝ) : ℂ) from
          trace_mul_real (p.isStarProjection x) (q.isStarProjection x), ← h0]; simp))
    have hsq : Continuous fun x => (Real.sqrt (trR (p x) (q x)))⁻¹ :=
      (Real.continuous_sqrt.comp hr).inv₀ fun x => (Real.sqrt_pos.2 (hpos x)).ne'
    exact (Complex.continuous_ofReal.comp hsq).smul (q.continuous.matrix_mul p.continuous)
  adjoint_mul x := piso_adj_mul ⟨p x, p.isStarProjection x, hp x⟩ ⟨q x, q.isStarProjection x, hq x⟩ (h x)
  mul_adjoint x := piso_mul_adj ⟨p x, p.isStarProjection x, hp x⟩ ⟨q x, q.isStarProjection x, hq x⟩ (h x)

/-! ### Slices -/

/-- The slice of a family on `X × I` at time `t`. -/
def sliceF (F : ProjectionFamily (X × I) (Fin N)) (t : I) : ProjectionFamily X (Fin N) where
  toFun x := F (x, t)
  continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
  isProjection x := F.isStarProjection (x, t)

theorem trace_self_rankOne (P : Grass 1 N) : trace (P.1 * P.1) = 1 := by
  rw [P.2.1.isIdempotentElem.eq, trace_one]

/-- **A rank-one path of projection families gives an isomorphism of its ends.** -/
theorem iso_of_rankOne_path {X : Type} [MetricSpace X] [CompactSpace X] (F : ProjectionFamily (X × I) (Fin N))
    (hF : ∀ z, (F z).rank = 1) : Nonempty (ProjectionIso (sliceF F 0) (sliceF F 1)) := by
  -- the trace function and its uniform continuity
  let Φ : X × I × I → ℂ := fun z => trace (F (z.1, z.2.1) * F (z.1, z.2.2))
  have hΦ : Continuous Φ :=
    ((F.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).matrix_mul
      (F.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).matrix_trace
  have hU := CompactSpace.uniformContinuous_of_continuous hΦ
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.uniformContinuous_iff.1 hU (1 / 2) (by norm_num)
  have hclose : ∀ (x : X) (s t : I), dist s t < δ → trace (F (x, s) * F (x, t)) ≠ 0 := by
    intro x s t hst h0
    have hd : dist ((x, s, s) : X × I × I) (x, s, t) < δ := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self]
      simpa [dist_comm] using hst
    have := hδΦ hd
    change dist (trace (F (x, s) * F (x, s))) (trace (F (x, s) * F (x, t))) < 1 / 2 at this
    rw [trace_self_rankOne ⟨F (x, s), F.isStarProjection _, hF _⟩, h0, dist_zero_right, norm_one] at this
    norm_num at this
  -- a fine subdivision
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hn' : (0 : ℝ) < n + 1 := by positivity
  let tt : ℕ → I := fun i => ⟨min 1 ((i : ℝ) / (n + 1)), by
    refine ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
  have htt0 : tt 0 = 0 := Subtype.ext (by simp [tt])
  have httn : tt (n + 1) = 1 := Subtype.ext (by simp [tt, div_self hn'.ne'])
  have hstep : ∀ i, dist (tt i) (tt (i + 1)) < δ := by
    intro i
    have h1 : dist (tt i) (tt (i + 1)) ≤ 1 / (n + 1) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [tt]
      have hm : |min 1 ((i : ℝ) / (n + 1)) - min 1 (((i + 1 : ℕ) : ℝ) / (n + 1))| ≤
          |(i : ℝ) / (n + 1) - ((i + 1 : ℕ) : ℝ) / (n + 1)| := abs_min_sub_min_le_max _ _ _ _ |>.trans
            (by simp)
      refine hm.trans (le_of_eq ?_)
      rw [show (i : ℝ) / (n + 1) - ((i + 1 : ℕ) : ℝ) / (n + 1) = -(1 / (n + 1)) by push_cast; field_simp; ring,
        abs_neg, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt h1 hn
  have hchain : ∀ i, Nonempty (ProjectionIso (sliceF F 0) (sliceF F (tt i))) := by
    intro i
    induction i with
    | zero => rw [htt0]; exact ⟨ProjectionIso.refl _⟩
    | succ i ih =>
      obtain ⟨e⟩ := ih
      exact ⟨e.trans (isoClose (sliceF F (tt i)) (sliceF F (tt (i + 1))) (fun x => hF _) (fun x => hF _)
        (fun x => hclose x _ _ (hstep i)))⟩
  rw [← httn]
  exact hchain (n + 1)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ProjectionFamilyClassifyingMap
