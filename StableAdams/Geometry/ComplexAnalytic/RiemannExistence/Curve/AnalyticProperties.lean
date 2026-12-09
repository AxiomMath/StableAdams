module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateAlgebraOverBase
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.CompactModelPointsSurjective
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.CompactModel
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.Unibranch
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic properties of normal curves

Let `A` be an integrally closed domain finite over `ℂ[t]`, with injective structure map, and
`R = A[1/g]` finite étale over `AS S` (the normal-curve setting), with `t : AffPt A → ℂ` the
coordinate and
`Z° = {t ∉ S}`:

* **`curve_analytic_props`**:
  * `AffPt R → AffPt A` is an open embedding onto `Z°`;
  * `t` is proper with finite fibres;
  * `Z°` is dense;
  * `AffPt A` is unibranch at the points over `S` with respect to `Z°`;
  * `AffPt A` is locally compact.

All of these come from the compact Riemann surface model `exists_curve_compactModel`.
-/

noncomputable section

open Set Topology Filter Polynomial StableAdams.AlgebraicPermutativeCategories OnePoint
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {S : Finset ℂ} {A R : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra ℂ[X] A]
  [IsScalarTower ℂ ℂ[X] A] [Module.Finite ℂ[X] A] [IsIntegrallyClosed A]
  [CommRing R] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R] [Algebra (AS S) R]
  [IsScalarTower ℂ (AS S) R] [Algebra ℂ[X] R] [IsScalarTower ℂ[X] A R] [IsScalarTower ℂ[X] (AS S) R]
  [Module.Finite (AS S) R] [Algebra.Etale (AS S) R] [IsLocalization.Away (algebraMap ℂ[X] A (gS S)) R]

/-- The coordinate on `AffPt A`. -/
abbrev tA (A : Type) [CommRing A] [Algebra ℂ A] [Algebra ℂ[X] A] (χ : AffPt A) : ℂ :=
  χ (algebraMap ℂ[X] A Polynomial.X)

/-- `Z° = {t ∉ S}`. -/
abbrev Zo (S : Finset ℂ) (A : Type) [CommRing A] [Algebra ℂ A] [Algebra ℂ[X] A] : Set (AffPt A) :=
  {χ | tA A χ ∉ (↑S : Set ℂ)}

set_option synthInstance.maxHeartbeats 200000 in
/-- **Analytic properties of normal curves.** -/
theorem curve_analytic_props (hinj : Function.Injective (algebraMap ℂ[X] A)) :
    IsOpenEmbedding (AffPt.comap (IsScalarTower.toAlgHom ℂ A R)) ∧
    range (AffPt.comap (IsScalarTower.toAlgHom ℂ A R)) = Zo S A ∧
    IsProperMap (tA A) ∧ (∀ t : ℂ, (tA A ⁻¹' {t}).Finite) ∧ Dense (Zo S A) ∧
    (∀ χ : AffPt A, tA A χ ∈ (↑S : Set ℂ) →
      ∀ U ∈ 𝓝 χ, ∃ V ∈ 𝓝 χ, V ⊆ U ∧ IsPreconnected (V ∩ Zo S A)) ∧
    LocallyCompactSpace (AffPt A) := by
  obtain ⟨X, tX, cX, hT2, hcpt, hman, q, ι, hq, hprop, hfib, hι, hdense, hrange, hqι, Ψ, hΨt, hΨι⟩ :=
    exists_curve_compactModel (S := S) (R := R) hinj
  have hΩo : IsOpen (Ωq q) := isOpen_range_coe.preimage hq.continuous
  have hπ : AffPt.comap (IsScalarTower.toAlgHom ℂ A R) = Ψ ∘ ιΩ (p := pR S R) hqι := by
    funext y
    exact (hΨι (ιΩ hqι y) y rfl).symm
  have htΨ : tA A ∘ Ψ = fun x : Ωq q => chart0 (q x) := funext fun x => hΨt x
  have hZo : Zo S A = Ψ '' range (ιΩ (p := pR S R) hqι) := by
    rw [range_ιΩ hqι hrange]
    ext χ
    constructor
    · intro hχ
      refine ⟨Ψ.symm χ, ?_, Ψ.apply_symm_apply χ⟩
      change chart0 (q (Ψ.symm χ)) ∉ (↑S : Set ℂ)
      rw [← hΨt, Ψ.apply_symm_apply]; exact hχ
    · rintro ⟨x, hx, rfl⟩
      change Ψ x (algebraMap ℂ[X] A Polynomial.X) ∉ (↑S : Set ℂ)
      rw [hΨt]; exact hx
  have hprT : IsProperMap (tA A) := by
    have : tA A = (fun x : Ωq q => chart0 (q x)) ∘ Ψ.symm := by
      rw [← htΨ]; funext χ; simp
    rw [this]
    exact (isProperMap_TΩ hq hprop).comp Ψ.symm.isProperMap
  refine ⟨?_, ?_, hprT, ?_, ?_, ?_, ?_⟩
  · rw [hπ]
    exact Ψ.isOpenEmbedding.comp (isOpenEmbedding_ιΩ hι hqι)
  · rw [hπ, range_comp, hZo]
  · intro t
    have : tA A ⁻¹' {t} = Ψ '' ((fun x : Ωq q => chart0 (q x)) ⁻¹' {t}) := by
      ext χ
      constructor
      · intro hχ
        refine ⟨Ψ.symm χ, ?_, Ψ.apply_symm_apply χ⟩
        change chart0 (q (Ψ.symm χ)) = t
        rw [← hΨt, Ψ.apply_symm_apply]; exact hχ
      · rintro ⟨x, hx, rfl⟩
        change Ψ x (algebraMap ℂ[X] A Polynomial.X) = t
        rw [hΨt]; exact hx
    rw [this]
    refine Set.Finite.image _ ((hfib (t : RS)).preimage Subtype.val_injective.injOn |>.subset ?_)
    intro x hx
    obtain ⟨z, hz⟩ := x.2
    change chart0 (q x.1) = t at hx
    change q x.1 = (t : RS)
    rw [← hz, chart0_coe] at hx
    rw [← hz, hx]
  · rw [hZo]
    exact Ψ.surjective.denseRange.dense_image Ψ.continuous (dense_range_ιΩ hqι hdense hΩo)
  · intro χ hχ
    have hpre : Ψ.symm ⁻¹' range (ιΩ (p := pR S R) hqι) = Zo S A := by
      rw [hZo]
      ext χ'
      simp only [mem_preimage, mem_image]
      constructor
      · intro h; exact ⟨_, h, Ψ.apply_symm_apply χ'⟩
      · rintro ⟨x, hx, rfl⟩; rwa [Ψ.symm_apply_apply]
    have h1 := unibranch_of_isLocalHomeomorph Ψ.symm.isLocalHomeomorph (x := χ)
      (O := range (ιΩ (p := pR S R) hqι))
      (unibranch_Ωq hq hqι hfib hrange (Ψ.symm χ) (by
        change chart0 (q (Ψ.symm χ)) ∈ (↑S : Set ℂ)
        rw [← hΨt, Ψ.apply_symm_apply]; exact hχ))
    rw [hpre] at h1
    exact h1
  · have : LocallyCompactSpace (Ωq q) := hΩo.locallyCompactSpace
    exact Ψ.symm.isOpenEmbedding.locallyCompactSpace

end Artin

end StableAdams.EtaleHomotopyType
