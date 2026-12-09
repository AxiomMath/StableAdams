module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DiscRetraction
public import Mathlib.RingTheory.Finiteness.Defs
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Curve.VanishingGETwo
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.Transport
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Disc windows of curves have no cohomology in degrees `≥ 2`

For a reduced `A` finite over `ℂ[x₀]` through `G`, with `coordMap G` a covering off the zeros of a
nonzero `H`, every disc window `{χ | ‖χ(G x₀)‖ ≤ R}` with `R` beyond the roots of `H` is a retract of `AffPt A`
(`hasRetract_disc`, the covering at infinity), so it has `H^{m+2} = 0` by `constCoh_curve_two`
(singular, reducible, disconnected and empty curves included). The coordinate exists for every reduced finite
`G` (`exists_noether_covering`).

* `curveCoord`, `continuous_curveCoord`;
* `exists_root_bound`: points beyond a radius avoid the roots of a nonzero one-variable `H`;
* **`isCoveringMap_curve_disc`**: the coordinate is a covering over `{‖z‖ ≥ R}`;
* **`curve_disc_two`**.
-/

noncomputable section

open Set Topology CategoryTheory StableAdams.EtaleHomotopyType MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- The curve coordinate `χ ↦ χ(G x₀)`. -/
def curveCoord (G : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] A) : TopCat.of (AffPt A) → ℂ := fun χ => χ (G (X 0))

lemma continuous_curveCoord (G : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] A) : Continuous (curveCoord G) :=
  AffPt.continuous_apply _

/-- Beyond some radius, `H ≠ 0` does not vanish. -/
lemma exists_root_bound (H : MvPolynomial (Fin 1) ℂ) (hH : H ≠ 0) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ w : ℂ, R₀ ≤ ‖w‖ → MvPolynomial.eval (fun _ => w) H ≠ 0 := by
  refine ⟨1 + ∑ j, ‖rootPts H j‖, by positivity, fun w hw => ?_⟩
  have hp : w ∈ Punct (rootPts H) := by
    intro j hj
    have := Finset.single_le_sum (f := fun j => ‖rootPts H j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j)
    rw [hj] at hw
    linarith
  exact mem_O_of H hH ⟨w, hp⟩

/-- **The curve coordinate is a covering at infinity.** -/
theorem isCoveringMap_curve_disc (G : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] A) {H : MvPolynomial (Fin 1) ℂ}
    (hcov : IsCoveringMapOn (coordMap G) {z | MvPolynomial.eval z H ≠ 0}) {R₀ R : ℝ}
    (hR₀ : ∀ w : ℂ, R₀ ≤ ‖w‖ → MvPolynomial.eval (fun _ => w) H ≠ 0) (hR : R₀ ≤ R) :
    IsCoveringMap (discProj (curveCoord G) R) := by
  let e1 := Homeomorph.funUnique (Fin 1) ℂ
  have hce : curveCoord G = e1 ∘ coordMap G := rfl
  have h := hcov.homeomorph_comp e1
  have hsub : {w : ℂ | R ≤ ‖w‖} ⊆ e1.symm ⁻¹' {z | MvPolynomial.eval z H ≠ 0} := fun w hw => by
    show MvPolynomial.eval (e1.symm w) H ≠ 0
    rw [fin1_eq (e1.symm w)]
    exact hR₀ w (hR.trans hw)
  have h' : IsCoveringMapOn (curveCoord G) {w : ℂ | R ≤ ‖w‖} := by
    rw [hce]; exact h.mono hsub
  exact h'.isCoveringMap_restrictPreimage

/-- **Disc windows of a curve have no cohomology in degrees `≥ 2`.** -/
theorem curve_disc_two (k : Type) [Field k] [IsReduced A] (G : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin 1) ℂ →+* A).Finite) {H : MvPolynomial (Fin 1) ℂ} (hH : H ≠ 0)
    (hcov : IsCoveringMapOn (coordMap G) {z | MvPolynomial.eval z H ≠ 0}) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R, R₀ ≤ R → ∀ (m : ℕ)
      (e : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of {χ : TopCat.of (AffPt A) | ‖curveCoord G χ‖ ≤ R})) (m + 2)),
      e = 0 := by
  obtain ⟨R₀, hR₀0, hR₀⟩ := exists_root_bound H hH
  refine ⟨R₀, hR₀0, fun R hR m e => ?_⟩
  exact constCoh_disc_zero (isCoveringMap_curve_disc G hcov hR₀ hR) k (continuous_curveCoord G)
    (hR₀0.trans_le hR) (constCoh_curve_two k G hG m) e

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
