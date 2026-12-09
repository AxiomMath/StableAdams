module

public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.HopfClass.ProjectionPath
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.LocallyConstantRank
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.HopfClass.AntisymmetricLine
import StableAdams.AlgebraicTopology.KTheory.LambdaRing.ExteriorPower
import StableAdams.AlgebraicTopology.KTheory.LambdaRing.GrassmannianTensor
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Hopf path on `ℂP¹ = G(1, 2)` at the stage `G(2, 4)`

* `entry_bound`, **`compactSpace_grass12`**: the rank-one projections of `ℂ²` have entries of modulus `≤ 1`; `G(1, 2)`
  (the actual base `ℂP¹` of the Hopf line) is compact;
* `e4 : Fin 2 × Fin 2 ≃ Fin 4`, `(a, b) ↦ 2a + b`;
* **`hopfGr t P : G(2, 4)`**: the path `Q_t(P)` reindexed, a rank-two projection (`hopfM_mem`, trace `2`), and
  `continuous_hopfGr` in `(t, P)`;
* `hopfLine : C(G(1,2), MS)`, the Hopf line `P ↦ ⟨1, P⟩`, and `hopfMap t`, `hopfMap_homotopic`: the maps
  `P ↦ ⟨2, Q_t(P)⟩` are homotopic for all `t`;
* **`hopfMap_zero`**: at `t = 0` the map is literally `sumS hopfLine hopfLine` (`H ⊕ H`).
-/

noncomputable section

open Matrix Topology StableAdams.ConnectiveComplexKTheory.KGeom
open scoped Kronecker unitInterval

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Hopf

/-! ### Compactness of the base -/

theorem trace_grass12 (P : Grass 1 2) : trace P.1 = 1 := by
  have := rank_eq_trace P.2.1.isIdempotentElem
  rw [P.2.2] at this; rw [← this]; simp

theorem herm_grass (P : Grass 1 2) : P.1ᴴ = P.1 :=
  (Matrix.star_eq_conjTranspose P.1).symm.trans P.2.1.isSelfAdjoint.star_eq

theorem diag_eq_normSq (P : Grass 1 2) (i : Fin 2) :
    P.1 i i = ∑ k, ((Complex.normSq (P.1 i k) : ℝ) : ℂ) := by
  have h := congrFun (congrFun P.2.1.isIdempotentElem.eq i) i
  rw [Matrix.mul_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : P.1 k i = star (P.1 i k) := by
    have := congrFun (congrFun (herm_grass P) k) i
    rw [conjTranspose_apply] at this; exact this.symm
  rw [hk]; exact Complex.mul_conj _

theorem entry_bound (P : Grass 1 2) (i j : Fin 2) : ‖P.1 i j‖ ≤ 1 := by
  have hre : ∀ i : Fin 2, (P.1 i i).re = ∑ k, Complex.normSq (P.1 i k) := fun i => by
    rw [diag_eq_normSq P i]; simp
  have hnn : ∀ i k : Fin 2, 0 ≤ Complex.normSq (P.1 i k) := fun _ _ => Complex.normSq_nonneg _
  have ht : (P.1 0 0).re + (P.1 1 1).re = 1 := by
    have := congrArg Complex.re (trace_grass12 P)
    rw [trace, Fin.sum_univ_two] at this; simpa using this
  have hle : Complex.normSq (P.1 i j) ≤ 1 := by
    have h1 : Complex.normSq (P.1 i j) ≤ (P.1 i i).re := by
      rw [hre, Fin.sum_univ_two]
      fin_cases j <;> simp <;> linarith [hnn i 0, hnn i 1]
    have h00 : (P.1 0 0).re ≤ 1 := by
      have := hre 1; rw [Fin.sum_univ_two] at this; linarith [hnn 1 0, hnn 1 1]
    have h11 : (P.1 1 1).re ≤ 1 := by
      have := hre 0; rw [Fin.sum_univ_two] at this; linarith [hnn 0 0, hnn 0 1]
    have h2 : (P.1 i i).re ≤ 1 := by
      match i with
      | 0 => exact h00
      | 1 => exact h11
    linarith
  rw [Complex.normSq_eq_norm_sq] at hle
  nlinarith [norm_nonneg (P.1 i j)]

/-- **The base `ℂP¹ = G(1, 2)` is compact.** -/
instance compactSpace_grass12 : CompactSpace (Grass 1 2) := by
  refine isCompact_iff_compactSpace.1 ?_
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hK.of_isClosed_subset (isClosed_grass 1 2) fun P hP i _ j _ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_bound ⟨P, hP⟩ i j

/-! ### The stage reindexing -/

/-- `(a, b) ↦ 2a + b`. -/
def e4 : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun i := (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
  left_inv p := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp <;> omega
  right_inv i := Fin.ext (by simp; omega)

/-- The stage matrix of the Hopf path. -/
def hopfM (t : ℝ) (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ := (Qt P t).submatrix e4.symm e4.symm

theorem trace_sub_e4 (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : trace (M.submatrix e4.symm e4.symm) = trace M := by
  simp only [trace, diag, submatrix_apply]
  exact Equiv.sum_comp e4.symm (fun p => M p p)

theorem hopfM_mem (t : ℝ) (P : Grass 1 2) : hopfM t P.1 ∈ Grass 2 4 := by
  have hP : P.1 * P.1 = P.1 := P.2.1.isIdempotentElem.eq
  have hidem : hopfM t P.1 * hopfM t P.1 = hopfM t P.1 := by
    unfold hopfM
    rw [submatrix_mul_equiv, qt_idem hP]
  refine ⟨isStarProjection_iff'.mpr ⟨hidem, ?_⟩, ?_⟩
  · rw [star_eq_conjTranspose, hopfM, conjTranspose_submatrix, qt_herm (herm_grass P)]
  · have h := rank_eq_trace (P := hopfM t P.1) hidem
    rw [hopfM, trace_sub_e4, trace_qt hP, trace_grass12 P, cpl_trace (trace_grass12 P)] at h
    exact_mod_cast (show ((hopfM t P.1).rank : ℂ) = ((2 : ℕ) : ℂ) by rw [hopfM, h]; norm_num)

/-- **The Hopf path at the stage `G(2, 4)`.** -/
def hopfGr (t : ℝ) (P : Grass 1 2) : Grass 2 4 := ⟨hopfM t P.1, hopfM_mem t P⟩

theorem continuous_qt : Continuous fun p : ℝ × Matrix (Fin 2) (Fin 2) ℂ => Qt p.2 p.1 := by
  have hα : Continuous fun t : ℝ => αt t := Complex.continuous_ofReal.comp (by fun_prop)
  have hβ : Continuous fun t : ℝ => βt t := Complex.continuous_ofReal.comp (by fun_prop)
  have hc : Continuous fun t : ℝ => ct t := (hα.mul hα).add (hβ.mul hβ)
  have hci : Continuous fun t : ℝ => (ct t)⁻¹ := hc.inv₀ ct_ne_zero
  have hM : Continuous fun t : ℝ => Mt 2 t := (hα.smul continuous_const).add (hβ.smul continuous_const)
  have hX : Continuous fun P : Matrix (Fin 2) (Fin 2) ℂ => XP P :=
    continuous_kron.comp (continuous_id.prodMk (continuous_const.sub continuous_id))
  have hPP : Continuous fun P : Matrix (Fin 2) (Fin 2) ℂ => P ⊗ₖ P := continuous_kron.comp (continuous_id.prodMk continuous_id)
  unfold Qt Rt
  exact (hPP.comp continuous_snd).add ((hci.comp continuous_fst).smul
    (((hM.comp continuous_fst).matrix_mul (hX.comp continuous_snd)).matrix_mul (hM.comp continuous_fst)))

theorem continuous_hopfGr : Continuous fun p : ℝ × Grass 1 2 => hopfGr p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_qt.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).matrix_submatrix _ _

/-! ### The classifying maps -/

/-- **The Hopf line** `P ↦ P` over `ℂP¹`. -/
def hopfLine : C(Grass 1 2, MS) := ⟨fun P => ⟨1, stgG 1 2 P⟩, continuous_sigmaMk.comp (Union.continuous_stg _ 2)⟩

/-- The rank-two maps along the Hopf path. -/
def hopfMap (t : I) : C(Grass 1 2, MS) :=
  ⟨fun P => ⟨2, stgG 2 4 (hopfGr t P)⟩, continuous_sigmaMk.comp ((Union.continuous_stg _ 4).comp
    (continuous_hopfGr.comp (continuous_const.prodMk continuous_id) :))⟩

/-- **The maps along the Hopf path are homotopic.** -/
theorem hopfMap_homotopic : (hopfMap 0).Homotopic (hopfMap 1) :=
  ⟨⟨⟨fun p => ⟨2, stgG 2 4 (hopfGr p.1 p.2)⟩, continuous_sigmaMk.comp ((Union.continuous_stg _ 4).comp
    (continuous_hopfGr.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) :))⟩,
    fun _ => rfl, fun _ => rfl⟩⟩

/-- The entries of `Q₀ = P ⊗ 1` at the stage. -/
theorem hopfM_zero_apply (P : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 4) :
    hopfM 0 P i j = P ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ * if i.1 % 2 = j.1 % 2 then 1 else 0 := by
  rw [hopfM, submatrix_apply, qt_zero]
  simp only [kroneckerMap_apply, Matrix.one_apply, e4, Equiv.coe_fn_symm_mk, Fin.ext_iff]

/-- **At `t = 0` the Hopf path is `H ⊕ H`.** -/
theorem hopfMap_zero : hopfMap 0 = sumS hopfLine hopfLine := by
  refine ContinuousMap.ext fun P => ?_
  refine sig_val_eq rfl ?_
  funext i j
  change padG 2 4 (hopfGr ((0 : I) : ℝ) P) i j = ilGfun (padG 1 2 P) (padG 1 2 P) i j
  rw [Set.Icc.coe_zero]
  by_cases hi : i < 4 <;> by_cases hj : j < 4
  · have h1 : padG 2 4 (hopfGr 0 P) i j = hopfM 0 P.1 ⟨i, hi⟩ ⟨j, hj⟩ := by simp [padG, hi, hj, hopfGr]
    rw [h1, hopfM_zero_apply]
    simp only [ilGfun, padG, show i / 2 < 2 by omega, show j / 2 < 2 by omega, dite_true]
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rcases Nat.mod_two_eq_zero_or_one j with h' | h' <;>
      simp [h, h']
  · simp [padG, hi, hj, ilGfun, show ¬ j / 2 < 2 by omega]
  · simp [padG, hi, ilGfun, show ¬ i / 2 < 2 by omega]
  · simp [padG, hi, ilGfun, show ¬ i / 2 < 2 by omega]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Hopf
