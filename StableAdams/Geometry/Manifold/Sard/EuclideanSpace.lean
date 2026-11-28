module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.Style
import StableAdams.Geometry.Manifold.Sard.Induction
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sard's theorem on Euclidean spaces, with corollaries

Main statements:

* `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.sard` — for a `C^∞` map `f` on an open set
  `U ⊆ EuclideanSpace ℝ (Fin p)`, the set of critical values
  `f '' {x ∈ U | ¬Surjective (fderivWithin ℝ f U x)}` is Lebesgue-null;
* `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.sard_global` — the global-domain version, with `fderiv`;
* `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.IsRegularValue`, `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.sard_dense_regular_values`,
  `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.sard_exists_regular_value_in_ball` — density of regular values.

Everything reduces to `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.sard_pi` via the
volume-preserving identification `EuclideanSpace ℝ (Fin n) ≃ (Fin n → ℝ)`.
-/

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

noncomputable section

open Function MeasureTheory Metric Set Filter
open scoped ContDiff Topology

variable {p q : ℕ}

/-! ## Transfer between `EuclideanSpace ℝ (Fin n)` and `Fin n → ℝ` -/

/-- Null sets in `Fin q → ℝ` pull back to null sets in `EuclideanSpace ℝ (Fin q)`
along the canonical identification. -/
theorem euclidean_null_of_pi_null {A : Set (EuclideanSpace ℝ (Fin q))}
    {B : Set (Fin q → ℝ)} (hAB : ∀ a ∈ A, WithLp.ofLp a ∈ B)
    (hB : volume B = 0) : volume A = 0 := by
  have hsub : A ⊆ WithLp.ofLp ⁻¹' B := fun a ha => hAB a ha
  refine measure_mono_null hsub ?_
  exact (PiLp.volume_preserving_ofLp
    (Fin q)).quasiMeasurePreserving.preimage_null hB

/-! ## Sard's theorem -/

/-- **Sard's theorem.**  Let `U ⊆ ℝ^p` be open and `f : ℝ^p → ℝ^q` a `C^∞` map
on `U`.  The set of critical values of `f` on `U` has Lebesgue measure zero. -/
theorem sard {U : Set (EuclideanSpace ℝ (Fin p))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' {x ∈ U | ¬Function.Surjective (fderivWithin ℝ f U x)}) = 0 := by
  -- replace `fderivWithin` by `fderiv`
  have hset : {x ∈ U | ¬Function.Surjective (fderivWithin ℝ f U x)}
      = {x ∈ U | ¬Function.Surjective (fderiv ℝ f x)} := by
    ext x
    constructor
    · rintro ⟨hxU, hx⟩
      exact ⟨hxU, by rwa [fderivWithin_of_isOpen hU hxU] at hx⟩
    · rintro ⟨hxU, hx⟩
      exact ⟨hxU, by rwa [fderivWithin_of_isOpen hU hxU]⟩
  rw [hset]
  -- transfer to `Fin p → ℝ`
  set eP := EuclideanSpace.equiv (Fin p) ℝ with hePdef
  set eQ := EuclideanSpace.equiv (Fin q) ℝ with heQdef
  set F : (Fin p → ℝ) → Fin q → ℝ := fun x => eQ (f (eP.symm x)) with hFdef
  set U' : Set (Fin p → ℝ) := ⇑eP.symm ⁻¹' U with hU'def
  have hU'open : IsOpen U' := hU.preimage eP.symm.continuous
  have hFsm : ContDiffOn ℝ ∞ F U' :=
    eQ.contDiff.comp_contDiffOn
      (hf.comp eP.symm.contDiff.contDiffOn fun x hx => hx)
  have hmain := sard_pi p q U' F hU'open hFsm
  refine euclidean_null_of_pi_null ?_ hmain
  rintro _ ⟨x, ⟨hxU, hxcrit⟩, rfl⟩
  refine ⟨eP x, ⟨?_, ?_⟩, ?_⟩
  · show eP.symm (eP x) ∈ U
    rw [eP.symm_apply_apply]
    exact hxU
  · -- non-surjectivity transfers
    intro hsurj
    apply hxcrit
    have hfdiff : DifferentiableAt ℝ f x :=
      (hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt infty_ne_zero
    have hFd : HasFDerivAt F
        ((eQ : EuclideanSpace ℝ (Fin q) →L[ℝ] (Fin q → ℝ)).comp
          ((fderiv ℝ f x).comp
            ((eP.symm : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p))))) (eP x) := by
      have h1 : HasFDerivAt (⇑eP.symm)
          ((eP.symm : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p))) (eP x) :=
        eP.symm.hasFDerivAt
      have h2 : HasFDerivAt f (fderiv ℝ f x) (eP.symm (eP x)) := by
        rw [eP.symm_apply_apply]
        exact hfdiff.hasFDerivAt
      exact (eQ.hasFDerivAt).comp _ (h2.comp _ h1)
    rw [hFd.fderiv] at hsurj
    intro y
    obtain ⟨ξ, hξ⟩ := hsurj (eQ y)
    refine ⟨eP.symm ξ, ?_⟩
    exact eQ.injective hξ
  · show eQ (f (eP.symm (eP x))) = WithLp.ofLp (f x)
    rw [eP.symm_apply_apply]
    rfl

/-- **Sard's theorem**, global-domain version. -/
theorem sard_global {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    (hf : ContDiff ℝ ∞ f) :
    volume (f '' {x | ¬Function.Surjective (fderiv ℝ f x)}) = 0 := by
  have h := sard isOpen_univ hf.contDiffOn
  simpa [fderivWithin_univ, Set.sep_univ] using h

/-! ## Regular values -/

/-- `y` is a regular value of `f` if the differential of `f` is surjective at
every preimage of `y`. -/
def IsRegularValue (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (y : EuclideanSpace ℝ (Fin q)) : Prop :=
  ∀ x, f x = y → Function.Surjective (fderiv ℝ f x)

/-- The set of regular values of a `C^∞` map is dense. -/
theorem sard_dense_regular_values
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    (hf : ContDiff ℝ ∞ f) : Dense {y | IsRegularValue f y} := by
  rw [dense_iff_inter_open]
  intro O hO hOne
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hsub : O ⊆ f '' {x | ¬Function.Surjective (fderiv ℝ f x)} := by
    intro y hyO
    have hyreg : ¬IsRegularValue f y := by
      intro hreg
      have : y ∈ O ∩ {y | IsRegularValue f y} := ⟨hyO, hreg⟩
      rw [hemp] at this
      exact this
    rw [IsRegularValue] at hyreg
    obtain ⟨x, hx⟩ := not_forall.1 hyreg
    obtain ⟨hfx, hnsurj⟩ := Classical.not_imp.1 hx
    exact ⟨x, hnsurj, hfx⟩
  have hpos : 0 < volume O := hO.measure_pos volume hOne
  exact absurd (measure_mono_null hsub (sard_global hf)) hpos.ne'

/-- Every ball in the target of a `C^∞` map contains a regular value. -/
theorem sard_exists_regular_value_in_ball
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    (hf : ContDiff ℝ ∞ f) (z : EuclideanSpace ℝ (Fin q)) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ Metric.ball z r, IsRegularValue f y := by
  obtain ⟨y, hy1, hy2⟩ := (sard_dense_regular_values hf).exists_mem_open
    Metric.isOpen_ball (Metric.nonempty_ball.2 hr)
  exact ⟨y, hy2, hy1⟩

end

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
