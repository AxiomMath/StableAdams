module

public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.HopfClass.Basic
public import StableAdams.AlgebraicTopology.KTheory.LambdaRing.ExteriorPowerLineMul
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.RankOneIsoOfHomotopy
import StableAdams.AlgebraicTopology.KTheory.LineBundle.Invertible
import StableAdams.Topology.Homotopy.WindingNumber.HomogeneityObstructionDegree
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# No positive tensor power of the Hopf line is trivial; the reduced Hopf class has infinite order

* `vZ w m`: the coordinate vector of `w^{⊗m}` in the nested pair coding; **`powZ_fact`**: if `A = λ · w w̄ᵀ` then
  the `m`-th tensor power of `A` is `λᵐ · vZ w m ⊗ conj (vZ w m)`; `vZ_smul`, `continuous_vZ`;
* `phiM u = (ūᵀu)⁻¹ · u ūᵀ`, the line of `u ∈ ℂ² ∖ 0` in `G(1, 2) = ℂP¹` (`phi_mem`, `phiM_smul`);
* `metricGrass12`: the subspace metric on `G(1, 2)` (topology replaced to be the given one);
* **`hopf_pow_ne_one`**: for `k ≥ 1`, `[H]ᵏ ≠ 1` in `VectS (ℂP¹)`. A homotopy `Hᵏ ≃ ℂ` gives (`iso_of_rankOne_path`) a partial isometry from `Hᵏ` to the trivial line, hence a continuous nowhere-zero section
  `s` of `Hᵏ`; then `u ↦ ⟨u^{⊗k}, s(ℓ_u)⟩ / |u|^{2k}` is continuous and nowhere zero on `ℂ² ∖ 0` with homogeneity
  `(cᵏ)⁻¹`, contradicting the winding obstruction (`WindingHomogeneityObstruction.not_nonvanishing_homogeneous_degree`);
* **`bott_nsmul_ne_zero`**, **`bott_zsmul_eq_zero_iff`**: with `hopf_pow_eq_one_of_bott_torsion`, the reduced
  Hopf class `bott = H - 1 ∈ K⁰(ℂP¹)` has infinite order: `z • bott = 0 ↔ z = 0`.
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped unitInterval ComplexOrder

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

open ProjectionFamilyClassifyingMap Hopf

/-! ### Tensor powers of a rank-one matrix -/

/-- The coordinates of `w^{⊗m}`. -/
def vZ (w : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => fun i => if i = 0 then 1 else 0
  | m + 1 => fun i => vZ w m (Nat.unpair i).1 * w (Nat.unpair i).2

theorem powZ_fact (A : ℕ → ℕ → ℂ) (lam : ℂ) (w : ℕ → ℂ)
    (hA : ∀ a c, A a c = lam * (w a * starRingEnd ℂ (w c))) :
    ∀ m i j, LineLam.powZ A m i j = lam ^ m * (vZ w m i * starRingEnd ℂ (vZ w m j))
  | 0, i, j => by
    simp only [LineLam.powZ, vZ, trivPlane_one_val', pow_zero, one_mul]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  | m + 1, i, j => by
    simp only [LineLam.powZ, vZ, tensZ, powZ_fact A lam w hA m, hA, map_mul]
    ring

theorem vZ_smul (c : ℂ) (w : ℕ → ℂ) : ∀ m i, vZ (c • w) m i = c ^ m * vZ w m i
  | 0, i => by simp [vZ]
  | m + 1, i => by
    simp only [vZ, vZ_smul c w m, Pi.smul_apply, smul_eq_mul]
    ring

theorem continuous_vZ {Y : Type} [TopologicalSpace Y] {w : Y → ℕ → ℂ} (hw : ∀ a, Continuous fun y => w y a) :
    ∀ m i, Continuous fun y => vZ (w y) m i
  | 0, i => by simp only [vZ]; exact continuous_const
  | m + 1, i => by simp only [vZ]; exact (continuous_vZ hw m _).mul (hw _)

/-! ### The line of a vector -/

/-- Padding of a vector of `ℂ²`. -/
def wpad (u : Fin 2 → ℂ) (a : ℕ) : ℂ := if h : a < 2 then u ⟨a, h⟩ else 0

theorem wpad_smul (c : ℂ) (u : Fin 2 → ℂ) : wpad (c • u) = c • wpad u := by
  funext a; simp only [wpad, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- `ūᵀ u`. -/
def rho (u : Fin 2 → ℂ) : ℂ := star u ⬝ᵥ u

theorem rho_ne {u : Fin 2 → ℂ} (hu : u ≠ 0) : rho u ≠ 0 :=
  (ne_of_gt (dotProduct_star_self_pos_iff.2 hu))

theorem star_rho (u : Fin 2 → ℂ) : star (rho u) = rho u := by
  have h := dotProduct_star_self_nonneg u
  rw [Complex.nonneg_iff] at h
  apply Complex.ext
  · simp [rho]
  · change -(rho u).im = (rho u).im
    have : (rho u).im = 0 := h.2.symm
    rw [this, neg_zero]

/-- `(ūᵀu)⁻¹ · u ūᵀ`. -/
def phiM (u : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (rho u)⁻¹ • vecMulVec u (star u)

theorem vecMulVec_smul_right (u v : Fin 2 → ℂ) (c : ℂ) : vecMulVec u (c • v) = c • vecMulVec u v := by
  ext i j; simp [vecMulVec_apply]; ring

theorem phi_mem {u : Fin 2 → ℂ} (hu : u ≠ 0) : phiM u ∈ Grass 1 2 := by
  have hr := rho_ne hu
  have hidem : phiM u * phiM u = phiM u := by
    unfold phiM
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul_right, smul_smul, smul_smul]
    congr 1
    change (rho u)⁻¹ * (rho u)⁻¹ * rho u = (rho u)⁻¹
    rw [mul_assoc, inv_mul_cancel₀ hr, mul_one]
  refine ⟨isStarProjection_iff'.mpr ⟨hidem, ?_⟩, ?_⟩
  · rw [star_eq_conjTranspose]
    unfold phiM
    rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star, star_inv₀, star_rho]
  · have h := rank_eq_trace hidem
    have ht : trace (phiM u) = 1 := by
      unfold phiM
      rw [trace_smul, trace_vecMulVec, dotProduct_comm, smul_eq_mul]
      exact inv_mul_cancel₀ hr
    rw [ht] at h
    exact_mod_cast h

theorem phiM_smul {c : ℂ} (hc : c ≠ 0) (u : Fin 2 → ℂ) : phiM (c • u) = phiM u := by
  have hcc : star c * c ≠ 0 := mul_ne_zero (star_ne_zero.2 hc) hc
  unfold phiM rho
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have e : vecMulVec (c • u) (star c • star u) = (star c * c) • vecMulVec u (star u) := by
    ext i j; simp [vecMulVec_apply]; ring
  rw [e, smul_smul]
  congr 1
  rw [show star c * (c * (star u ⬝ᵥ u)) = (star c * c) * (star u ⬝ᵥ u) by ring, mul_inv, mul_assoc,
    mul_comm (star c * c)⁻¹, mul_assoc, mul_inv_cancel₀ hcc, mul_one]

theorem padG_phi {u : Fin 2 → ℂ} (hu : u ≠ 0) (a c : ℕ) :
    padG 1 2 ⟨phiM u, phi_mem hu⟩ a c = (rho u)⁻¹ * (wpad u a * starRingEnd ℂ (wpad u c)) := by
  unfold padG wpad
  split_ifs <;> simp [phiM, vecMulVec_apply]

/-! ### A metric on `ℂP¹` -/

/-- The subspace metric on `G(1, 2)`, with the given topology. -/
@[reducible] def metricGrass12 : MetricSpace (Grass 1 2) :=
  @MetricSpace.replaceTopology _ _
    (@MetricSpace.induced (Grass 1 2) (Fin 2 → Fin 2 → ℂ) (fun P => P.1) Subtype.val_injective
      (inferInstance : MetricSpace (Fin 2 → Fin 2 → ℂ))) rfl

/-! ### The obstruction -/

/-- **No positive tensor power of the Hopf line is trivial.** -/
theorem hopf_pow_ne_one (k : ℕ) (hk : 0 < k) : (⟦hopfLine⟧ : VectS (Grass 1 2)) ^ k ≠ 1 := by
  intro h
  rw [pow_mk] at h
  obtain ⟨H⟩ := Quotient.exact h
  obtain ⟨M₀, hM₀⟩ := exists_good (homR H)
  let M := max M₀ 1
  have hM : Good (homR H) M := good_mono hM₀ (le_max_left _ _)
  have hM1 : 1 ≤ M := le_max_right _ _
  let F := famOf (homR H) M hM
  -- all values have rank one
  have hrank : ∀ z, (homR H z).1 = 1 := by
    rintro ⟨P, t⟩
    have hc : Continuous fun s : I => (H (s, P)).1 :=
      continuous_rankMS (H.toContinuousMap.comp ⟨fun s => (s, P), by fun_prop⟩)
    have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) hc (x := t) (y := 0)
    change (H (t, P)).1 = 1
    rw [this, H.apply_zero, powR_rank]
    change (1 : ℕ) ^ k = 1
    exact one_pow k
  have hFr : ∀ z, (F z).rank = 1 := fun z => (rank_of_good hM z).trans (hrank z)
  obtain ⟨e'⟩ := @iso_of_rankOne_path M (Grass 1 2) metricGrass12 compactSpace_grass12 F hFr
  have e : ProjectionIso (sliceF F 0) (sliceF F 1) := e'
  -- the two ends
  have hs0 : ∀ P, (sliceF F 0) P = matF (powR hopfLine k) M P := fun P => matF_homR_zero H M P
  have hs1 : ∀ P, (sliceF F 1) P = matF lineS M P := fun P => matF_homR_one H M P
  have hF0 : ∀ (u : Fin 2 → ℂ) (hu : u ≠ 0) (i j : Fin M), (sliceF F 0) ⟨phiM u, phi_mem hu⟩ i j =
      (rho u)⁻¹ ^ k * (vZ (wpad u) k i * starRingEnd ℂ (vZ (wpad u) k j)) := fun u hu i j => by
    rw [hs0]
    change (powR hopfLine k ⟨phiM u, phi_mem hu⟩).2.1 i j = _
    rw [powR_val]
    exact powZ_fact _ _ _ (padG_phi hu) k i j
  -- the section
  let e₀ : Fin M → ℂ := Pi.single ⟨0, hM1⟩ 1
  let s : Grass 1 2 → Fin M → ℂ := fun P => (e.hom P)ᴴ *ᵥ e₀
  have hE : ∀ P, (sliceF F 1) P *ᵥ e₀ = e₀ := fun P => by
    rw [hs1]
    funext i
    simp only [mulVec, dotProduct, matF, Matrix.of_apply, e₀, Pi.single_apply]
    rw [Finset.sum_eq_single ⟨0, hM1⟩ (fun j _ hj => by simp [hj]) (by simp)]
    change lineS.toFun P |>.2.1 i 0 * 1 = _
    simp only [lineS, ContinuousMap.const_apply, ContinuousMap.toFun_eq_coe, mul_one]
    rw [trivPlane_one_val']
    by_cases hi : (i : ℕ) = 0
    · have : i = ⟨0, hM1⟩ := Fin.ext hi
      simp [this]
    · have : i ≠ ⟨0, hM1⟩ := fun h' => hi (by rw [h'])
      simp [hi, this]
  have hs_fix : ∀ P, (sliceF F 0) P *ᵥ s P = s P := fun P => by
    change (sliceF F 0) P *ᵥ ((e.hom P)ᴴ *ᵥ e₀) = (e.hom P)ᴴ *ᵥ e₀
    rw [← e.adjoint_mul P, mulVec_mulVec, Matrix.mul_assoc, e.mul_adjoint P, ← mulVec_mulVec, hE]
  have hs_ne : ∀ P, s P ≠ 0 := fun P h0 => by
    have h1 : e.hom P *ᵥ s P = e₀ := by
      change e.hom P *ᵥ ((e.hom P)ᴴ *ᵥ e₀) = e₀
      rw [mulVec_mulVec, e.mul_adjoint P, hE]
    rw [h0, mulVec_zero] at h1
    have := congrFun h1 ⟨0, hM1⟩
    simp [e₀] at this
  have hs_cont : Continuous s :=
    (e.continuous_hom.matrix_conjTranspose).matrix_mulVec continuous_const
  -- the scalar
  let g0 : (Fin 2 → ℂ) → ℂ := fun u =>
    if hu : u ≠ 0 then ∑ j : Fin M, starRingEnd ℂ (vZ (wpad u) k j) * s ⟨phiM u, phi_mem hu⟩ j else 0
  let G : (Fin 2 → ℂ) → ℂ := fun u => g0 u * ((rho u) ^ k)⁻¹
  have hG0 : ∀ u (hu : u ≠ 0), g0 u ≠ 0 := by
    intro u hu h0
    apply hs_ne ⟨phiM u, phi_mem hu⟩
    funext i
    have hfix := congrFun (hs_fix ⟨phiM u, phi_mem hu⟩) i
    simp only [mulVec, dotProduct, hF0 u hu] at hfix
    have hg : ∑ j : Fin M, starRingEnd ℂ (vZ (wpad u) k j) * s ⟨phiM u, phi_mem hu⟩ j = 0 := by
      have := h0; simp only [g0, dite_eq_left hu] at this; exact this
    rw [← hfix]
    simp only [Pi.zero_apply]
    have : ∀ j : Fin M, (rho u)⁻¹ ^ k * (vZ (wpad u) k ↑i * starRingEnd ℂ (vZ (wpad u) k ↑j)) *
        s ⟨phiM u, phi_mem hu⟩ j = ((rho u)⁻¹ ^ k * vZ (wpad u) k ↑i) *
          (starRingEnd ℂ (vZ (wpad u) k ↑j) * s ⟨phiM u, phi_mem hu⟩ j) := fun j => by ring
    simp_rw [this]
    rw [← Finset.mul_sum, hg, mul_zero]
  have hG_ne : ∀ z : Fin 2 → ℂ, z ≠ 0 → G z ≠ 0 := fun z hz =>
    mul_ne_zero (hG0 z hz) (inv_ne_zero (pow_ne_zero _ (rho_ne hz)))
  have hG_hom : ∀ (c : ℂ) (z : Fin 2 → ℂ), c ≠ 0 → z ≠ 0 → G (c • z) = (c ^ k)⁻¹ * G z := by
    intro c z hc hz
    have hcz : c • z ≠ 0 := smul_ne_zero hc hz
    have hrho : rho (c • z) = (star c * c) * rho z := by
      unfold rho; rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    have hph : (⟨phiM (c • z), phi_mem hcz⟩ : Grass 1 2) = ⟨phiM z, phi_mem hz⟩ := Subtype.ext (phiM_smul hc z)
    simp only [G, g0, dite_eq_left hcz, dite_eq_left hz, hph, wpad_smul, vZ_smul, map_mul, map_pow, hrho]
    have hsc : starRingEnd ℂ c ≠ 0 := (map_ne_zero _).2 hc
    have hstar : star c = starRingEnd ℂ c := rfl
    rw [hstar, mul_pow, mul_pow]
    have : ∑ j : Fin M, (starRingEnd ℂ c) ^ k * starRingEnd ℂ (vZ (wpad z) k ↑j) * s ⟨phiM z, phi_mem hz⟩ j =
        (starRingEnd ℂ c) ^ k * ∑ j : Fin M, starRingEnd ℂ (vZ (wpad z) k ↑j) * s ⟨phiM z, phi_mem hz⟩ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    field_simp
  have hG_cont : ContinuousOn G (WindingHomogeneityObstruction.punctured 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hphi : Continuous fun u : {u : Fin 2 → ℂ // u ≠ 0} => (⟨phiM u.1, phi_mem u.2⟩ : Grass 1 2) := by
      refine Continuous.subtype_mk ?_ _
      have hr : Continuous fun u : {u : Fin 2 → ℂ // u ≠ 0} => rho u.1 := by
        show Continuous fun u : {u : Fin 2 → ℂ // u ≠ 0} => ∑ i, star (u.1 i) * u.1 i
        exact continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp continuous_subtype_val).star.mul ((continuous_apply i).comp continuous_subtype_val)
      have hri : Continuous fun u : {u : Fin 2 → ℂ // u ≠ 0} => (rho u.1)⁻¹ := hr.inv₀ fun u => rho_ne u.2
      exact hri.smul (continuous_matrix fun i j =>
        ((continuous_apply i).comp continuous_subtype_val).mul
          ((continuous_apply j).comp continuous_subtype_val).star)
    have hw : ∀ a, Continuous fun u : {u : Fin 2 → ℂ // u ≠ 0} => wpad u.1 a := fun a => by
      unfold wpad; split_ifs
      · exact (continuous_apply _).comp continuous_subtype_val
      · exact continuous_const
    have hsum : Continuous fun u : {u : Fin 2 → ℂ // u ≠ 0} =>
        (∑ j : Fin M, starRingEnd ℂ (vZ (wpad u.1) k j) * s ⟨phiM u.1, phi_mem u.2⟩ j) * ((rho u.1) ^ k)⁻¹ := by
      refine Continuous.mul ?_ ?_
      · exact continuous_finsetSum _ fun j _ =>
          ((continuous_vZ hw k j).star).mul ((continuous_apply j).comp (hs_cont.comp hphi))
      · have hr : Continuous fun u : {u : Fin 2 → ℂ // u ≠ 0} => rho u.1 := by
          show Continuous fun u : {u : Fin 2 → ℂ // u ≠ 0} => ∑ i, star (u.1 i) * u.1 i
          exact continuous_finsetSum _ fun i _ =>
            ((continuous_apply i).comp continuous_subtype_val).star.mul
              ((continuous_apply i).comp continuous_subtype_val)
        exact (hr.pow k).inv₀ fun u => pow_ne_zero _ (rho_ne u.2)
    refine hsum.congr fun u => ?_
    change _ = g0 u.1 * ((rho u.1) ^ k)⁻¹
    simp only [g0, dite_eq_left u.2]
  exact WindingHomogeneityObstruction.not_nonvanishing_homogeneous_degree (N := 1) le_rfl k hk G hG_cont hG_hom hG_ne

/-- **The reduced Hopf class has infinite order.** -/
theorem bott_nsmul_ne_zero (k : ℕ) (hk : 0 < k) : k • bott ≠ 0 := fun h =>
  hopf_pow_ne_one k hk (hopf_pow_eq_one_of_bott_torsion k h)

theorem bott_zsmul_eq_zero_iff (z : ℤ) : z • bott = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hz
    rcases Int.natAbs_eq z with e | e
    · rw [e, natCast_zsmul] at h
      exact bott_nsmul_ne_zero _ (Int.natAbs_pos.2 hz) h
    · rw [e, neg_zsmul, natCast_zsmul, neg_eq_zero] at h
      exact bott_nsmul_ne_zero _ (Int.natAbs_pos.2 hz) h
  · rintro rfl; exact zero_zsmul _

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
