module

public import StableAdams.Topology.Homotopy.Pointed.NondegenerateBasepoint
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.GradedObjects
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Nondegenerate basepoints and units

The concrete well-pointedness hypotheses of `GradedTPC`:
* `hasHEPk_one_GL`: `{1} ⊂ GL_i` has the k-ified HEP, by the straight-line contraction
  `a ↦ 1 - (1 - s)(1 - a)` on `‖a - 1‖ < 1` (Neumann series; `ℓ^∞` operator norm);
* `hasHEPk_ptX`: `{∞} ⊂ 𝕊^i` for `i > 0` (normalized segments on the stereographic sphere), and the
  point `𝕊^0`.
-/

noncomputable section

open unitInterval Topology Set StableAdams.ArithmeticFractureSquare.NDR StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction Matrix OnePoint Metric

namespace StableAdams.ConnectiveComplexKTheory.Graded

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### The contraction of `GL_i` near `1` -/

/-- `δ(a) = ‖a - 1‖`. -/
def glδ (i : ℕ) : C(MatrixUnits i, ℝ) :=
  ⟨fun a => ‖(a : Mat i) - 1‖, continuous_norm.comp (Units.continuous_val.sub continuous_const)⟩

theorem small_smul {i : ℕ} {a : MatrixUnits i} (ha : glδ i a < 1) (s : I) :
    ‖((1 - (s : ℝ) : ℝ) : ℂ) • (1 - (a : Mat i))‖ < 1 := by
  change ‖(a : Mat i) - 1‖ < 1 at ha
  rw [norm_smul, norm_sub_rev]
  have h0 : ‖((1 - (s : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [s.2.1, s.2.2]
  calc ‖((1 - (s : ℝ) : ℝ) : ℂ)‖ * ‖(a : Mat i) - 1‖ ≤ 1 * ‖(a : Mat i) - 1‖ :=
        mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact ha

/-- The point `1 - (1 - s)(1 - a)` of the segment from `a` to `1`, as a unit. -/
def glSeg {i : ℕ} (a : MatrixUnits i) (ha : glδ i a < 1) (s : I) : MatrixUnits i :=
  Units.oneSub _ (small_smul ha s)

theorem glSeg_val {i : ℕ} (a : MatrixUnits i) (ha : glδ i a < 1) (s : I) :
    (glSeg a ha s : Mat i) = 1 - ((1 - (s : ℝ) : ℝ) : ℂ) • (1 - (a : Mat i)) := Units.val_oneSub _ _

theorem continuous_glSeg (i : ℕ) :
    Continuous fun q : {a : MatrixUnits i // glδ i a < 1} × I => glSeg q.1.1 q.1.2 q.2 := by
  have hv : Continuous fun q : {a : MatrixUnits i // glδ i a < 1} × I =>
      (1 : Mat i) - ((1 - (q.2 : ℝ) : ℝ) : ℂ) • (1 - (q.1.1 : Mat i)) :=
    continuous_const.sub ((Complex.continuous_ofReal.comp (continuous_const.sub
      (continuous_subtype_val.comp continuous_snd))).smul (continuous_const.sub
        (Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst))))
  refine Units.continuous_iff.2 ⟨hv.congr fun q => (glSeg_val _ _ _).symm, ?_⟩
  refine continuous_iff_continuousAt.2 fun q => ?_
  have hinv : ∀ q : {a : MatrixUnits i // glδ i a < 1} × I,
      ((glSeg q.1.1 q.1.2 q.2)⁻¹ : MatrixUnits i).val =
        Ring.inverse ((1 : Mat i) - ((1 - (q.2 : ℝ) : ℝ) : ℂ) • (1 - (q.1.1 : Mat i))) := fun q => by
    rw [NormedRing.inverse_one_sub _ (small_smul q.1.2 q.2)]; rfl
  simp only [hinv]
  have h1 := NormedRing.inverse_continuousAt (glSeg q.1.1 q.1.2 q.2)
  rw [show ((glSeg q.1.1 q.1.2 q.2 : MatrixUnits i) : Mat i) = _ from glSeg_val _ _ _] at h1
  exact ContinuousAt.comp (g := Ring.inverse) (f := fun q : {a : MatrixUnits i // glδ i a < 1} × I =>
    (1 : Mat i) - ((1 - (q.2 : ℝ) : ℝ) : ℂ) • (1 - (q.1.1 : Mat i))) h1 hv.continuousAt

/-- **The local contraction of `GL_i` onto `1`.** -/
def glContraction (i : ℕ) : LocalContraction (1 : MatrixUnits i) where
  δ := glδ i
  δ_nonneg a := norm_nonneg ((a : Mat i) - 1)
  δ_eq_zero a := by
    change ‖(a : Mat i) - 1‖ = 0 ↔ a = 1
    rw [norm_eq_zero, sub_eq_zero]
    exact ⟨fun h => Units.ext h, fun h => by rw [h]; rfl⟩
  K := ⟨fun q => glSeg q.1.1 q.1.2 q.2, continuous_glSeg i⟩
  K_zero q := Units.ext (by
    change (glSeg q.1 q.2 0 : Mat i) = q.1
    rw [glSeg_val]; simp)
  K_one q := Units.ext (by
    change (glSeg q.1 q.2 1 : Mat i) = 1
    rw [glSeg_val]; simp)
  K_fix hp s := Units.ext (by
    change (glSeg 1 hp s : Mat i) = 1
    rw [glSeg_val]; simp)

/-- **The unit of `GL_i` is a nondegenerate basepoint.** -/
theorem hasHEPk_one_GL (i : ℕ) : HasHEPk ({1} : Set (MatrixUnits i)) :=
  hasHEPk_of_isClosedHEP (closed_hep_of_ndr (glContraction i).ndr)

/-! ### The sphere at its basepoint -/

section Sphere

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : sphere (0 : E) 1)

/-- `δ(y) = ‖y - q‖` on the unit sphere. -/
def sphδ : C(sphere (0 : E) 1, ℝ) :=
  ⟨fun y => ‖(y : E) - q‖, continuous_norm.comp (continuous_subtype_val.sub continuous_const)⟩

theorem norm_sphere (y : sphere (0 : E) 1) : ‖(y : E)‖ = 1 := by
  simpa using y.2

/-- The segment from `y` to `q`. -/
def segV (y : sphere (0 : E) 1) (s : I) : E := (y : E) + (s : ℝ) • ((q : E) - y)

theorem segV_ne_zero {y : sphere (0 : E) 1} (hy : sphδ q y < 1) (s : I) : segV q y s ≠ 0 := by
  intro h
  have hy' : ‖(y : E) - q‖ < 1 := hy
  have h1 : ‖(y : E)‖ ≤ ‖segV q y s‖ + ‖(s : ℝ) • ((q : E) - y)‖ := by
    have := norm_sub_le (segV q y s) ((s : ℝ) • ((q : E) - y))
    simpa [segV] using this
  rw [h, norm_zero, zero_add, norm_smul, norm_sphere, Real.norm_eq_abs, abs_of_nonneg s.2.1,
    norm_sub_rev] at h1
  have : (s : ℝ) * ‖(y : E) - q‖ < 1 := by
    calc (s : ℝ) * ‖(y : E) - q‖ ≤ 1 * ‖(y : E) - q‖ :=
          mul_le_mul_of_nonneg_right s.2.2 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy'
  linarith

/-- The normalized segment. -/
def sphSeg (y : sphere (0 : E) 1) (hy : sphδ q y < 1) (s : I) : sphere (0 : E) 1 :=
  ⟨‖segV q y s‖⁻¹ • segV q y s, by
    rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm (segV_ne_zero q hy s)⟩

theorem sphSeg_of_norm {y : sphere (0 : E) 1} (hy : sphδ q y < 1) {s : I} {z : sphere (0 : E) 1}
    (hz : segV q y s = z) : sphSeg q y hy s = z := by
  apply Subtype.ext
  change ‖segV q y s‖⁻¹ • segV q y s = (z : E)
  rw [hz, norm_sphere, inv_one, one_smul]

/-- **The local contraction of the sphere onto `q`.** -/
def sphContraction : LocalContraction q where
  δ := sphδ q
  δ_nonneg y := norm_nonneg ((y : E) - q)
  δ_eq_zero y := by
    change ‖(y : E) - q‖ = 0 ↔ y = q
    rw [norm_eq_zero, sub_eq_zero]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
  K := ⟨fun p => sphSeg q p.1.1 p.1.2 p.2, by
    have hv : Continuous fun p : {y // sphδ q y < 1} × I => segV q p.1.1 p.2 :=
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_snd).smul (continuous_const.sub
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))))
    refine Continuous.subtype_mk ((hv.norm.inv₀ fun p => ?_).smul hv) _
    exact norm_ne_zero_iff.2 (segV_ne_zero q p.1.2 p.2)⟩
  K_zero p := sphSeg_of_norm q p.2 (by simp [segV])
  K_one p := sphSeg_of_norm q p.2 (by simp [segV])
  K_fix hp s := sphSeg_of_norm q hp (by simp [segV])

end Sphere

/-- `𝕊^{k+1} ≃ₜ S^{2k+2}`. -/
def sphXSphere (k : ℕ) :
    SphX (k + 1) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin (k + 1)) + 1))) 1 :=
  (sphXHomeo (Nat.succ_pos k)).trans (csHomeo (Fin (k + 1)))

theorem ptX_eq_univ : ({ptX 0} : Set (SphX 0)) = Set.univ :=
  Set.eq_univ_of_forall fun x => Subsingleton.elim x (ptX 0)

/-- **The basepoint of `𝕊^i` is nondegenerate**, for every `i` (for `i = 0` it is the whole point). -/
theorem hasHEPk_ptX : ∀ i, HasHEPk ({ptX i} : Set (SphX i))
  | 0 => by
    rw [ptX_eq_univ]
    exact hasHEPk_of_isClosedHEP (closed_hep_of_ndr (ndrUniv (SphX 0)))
  | k + 1 => by
    have D := NDRPair.transport (sphXSphere k)
      (sphContraction ((sphXSphere k) (ptX (k + 1)))).ndr
    rw [Homeomorph.symm_apply_apply] at D
    exact hasHEPk_of_isClosedHEP (closed_hep_of_ndr D)

end StableAdams.ConnectiveComplexKTheory.Graded
