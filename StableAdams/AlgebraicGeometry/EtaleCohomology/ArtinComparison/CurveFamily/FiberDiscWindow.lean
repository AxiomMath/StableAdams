module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.CurveDiscWindow
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.FullFiberCohomology
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.ComplexPoints
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.AnalyticCovering
import StableAdams.RingTheory.Etale.GenericEtale
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Disc windows of the fibres of a finite projection have no `H^{≥2}`

The fibre input of the curve-family relative comparison at an
arbitrary (in particular bad) base point. Let `G : ℂ[x₀, …, x_m] → A` be finite. For every base point `v ∈ ℂ^m`, the
fibre `{x | x(G x_{i+1}) = vᵢ}` is the point space of the reduced fibre curve `A ⧸ √(G x_{i+1} - vᵢ)`, finite over
`ℂ[x₀]` (`finite_fibCurveMap`). Its coordinate `x₀` itself (no change of coordinates in one variable) is a
covering off the zeros of a nonzero `H` (generic étaleness), so the disc windows
`{x in the fibre | ‖x(G x₀)‖ ≤ R}` have `H^{n+2} = 0` for all `R` beyond a radius depending on `v`. Singular fibres,
and fibres through bad points, are included: no hypothesis on `v`.

* **`exists_covering_coord_one`**, **`curve_disc_two_self`**: the given coordinate of a reduced curve;
* `fibreDiscSet`, **`fibreDiscHomeo`**: the fibre disc window as the disc window of the fibre curve;
* **`fibre_disc_two`**.
-/

noncomputable section

open Set Topology CategoryTheory StableAdams.EtaleHomotopyType MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

/-- **The given coordinate of a reduced curve finite over a line is a covering off a finite set.** -/
theorem exists_covering_coord_one {S : Type} [CommRing S] [Algebra ℂ S] [IsReduced S]
    (g : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] S) (hg : (g : MvPolynomial (Fin 1) ℂ →+* S).Finite) :
    ∃ H : MvPolynomial (Fin 1) ℂ, H ≠ 0 ∧ IsCoveringMapOn (coordMap g) {z | MvPolynomial.eval z H ≠ 0} := by
  let _ : Algebra (MvPolynomial (Fin 1) ℂ) S := (g : MvPolynomial (Fin 1) ℂ →+* S).toAlgebra
  have : Module.Finite (MvPolynomial (Fin 1) ℂ) S := hg
  obtain ⟨h, hh0, het⟩ := exists_etale_away (MvPolynomial (Fin 1) ℂ) S
  refine ⟨h, hh0, isCoveringMapOn_coordMap hg h ?_⟩
  have h1 := RingHom.etale_algebraMap.2 het
  rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin 1) ℂ) S
    (Localization.Away (algebraMap (MvPolynomial (Fin 1) ℂ) S h))] at h1
  exact h1

/-- **Large disc windows in the given coordinate of a reduced curve have no `H^{≥2}`.** -/
theorem curve_disc_two_self (k : Type) [Field k] {S : Type} [CommRing S] [Algebra ℂ S] [IsReduced S]
    (g : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] S) (hg : (g : MvPolynomial (Fin 1) ℂ →+* S).Finite) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R, R₀ ≤ R → ∀ (n : ℕ)
      (e : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of {χ : TopCat.of (AffPt S) | ‖curveCoord g χ‖ ≤ R})) (n + 2)),
      e = 0 := by
  obtain ⟨H, hH, hcov⟩ := exists_covering_coord_one g hg
  exact curve_disc_two k g hg hH hcov

variable {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ} (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)

/-- The disc window of the fibre over `v`. -/
def fibreDiscSet (v : Fin m → ℂ) (R : ℝ) : Set (AffPt A) :=
  {x | (∀ i, x (G (X i.succ)) = v i) ∧ ‖x (G (X 0))‖ ≤ R}

/-- **The fibre disc window is the disc window of the reduced fibre curve.** -/
def fibreDiscHomeo (v : Fin m → ℂ) (R : ℝ) :
    {χ : TopCat.of (AffPt (A ⧸ (fibIdeal G v).radical)) | ‖curveCoord (fibCurveMap G v) χ‖ ≤ R} ≃ₜ
      fibreDiscSet G v R :=
  embHomeo ((IsEmbedding.subtypeVal.comp (quotPtHomeo (fibIdeal G v).radical).isEmbedding).comp
    IsEmbedding.subtypeVal) (by
    have hc : ∀ χ : AffPt (A ⧸ (fibIdeal G v).radical),
        curveCoord (fibCurveMap G v) χ = ((quotPtHomeo (fibIdeal G v).radical χ : AffPt A)) (G (X 0)) := by
      intro χ
      simp [curveCoord, fibCurveMap, quotPtHomeo]
      rfl
    ext x
    simp only [Set.mem_range, Function.comp_apply, Subtype.exists]
    constructor
    · rintro ⟨χ, hχ, rfl⟩
      refine ⟨(mem_zeroSet_fibIdeal_iff G v _).1 ?_, ?_⟩
      · rw [zeroSet_radical]; exact (quotPtHomeo (fibIdeal G v).radical χ).2
      · rw [← hc]; exact hχ
    · rintro ⟨hx, hR⟩
      have hz : x ∈ zeroSet (fibIdeal G v).radical := by
        rw [← zeroSet_radical]; exact (mem_zeroSet_fibIdeal_iff G v x).2 hx
      refine ⟨(quotPtHomeo (fibIdeal G v).radical).symm ⟨x, hz⟩, ?_, ?_⟩
      · show ‖curveCoord (fibCurveMap G v) _‖ ≤ R
        rw [hc, Homeomorph.apply_symm_apply]; exact hR
      · rw [Homeomorph.apply_symm_apply])

/-- **Disc windows of the fibres of a finite projection have no cohomology in degrees `≥ 2`**, at every base point
(singular fibres included). -/
theorem fibre_disc_two (k : Type) [Field k] (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    (v : Fin m → ℂ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R, R₀ ≤ R → ∀ (n : ℕ)
      (e : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (fibreDiscSet G v R))) (n + 2)), e = 0 := by
  obtain ⟨R₀, hR₀, h⟩ := curve_disc_two_self k (fibCurveMap G v) (finite_fibCurveMap G hG v)
  exact ⟨R₀, hR₀, fun R hR n e =>
    constCoh_eq_zero_of_homeo k (fibreDiscHomeo G v R).symm (n + 2) (h R hR n) e⟩

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
