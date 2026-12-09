module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.AnalyticCovering
import StableAdams.RingTheory.Etale.GenericEtale
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.NoetherPosition
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Moving the covering hypersurface into Noether position

* **`exists_noether_covering`**: if `A` is reduced and `G : ℂ[x₀, …, x_m] → A` is finite, there are a finite
  `G' = G ∘ T⁻¹` (`T` the coordinate change of `exists_noetherPos`) and `H = T h` in Noether position in `x₀` such that the analytic
  projection of `G'` is a covering map off `{H = 0}`. Here `h ≠ 0` is the generic-étaleness element, and
  `G' H = G h`, so the étale localization at `h` is literally the one `isCoveringMapOn_coordMap` needs, composed with the bijection `T⁻¹`.
-/

noncomputable section

open MvPolynomial Topology unitInterval

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {A : Type} [CommRing A] [Algebra ℂ A] [IsReduced A] {m : ℕ}

/-- **Noether position for the covering hypersurface of a finite projection.** -/
theorem exists_noether_covering (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite) :
    ∃ (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) (H : MvPolynomial (Fin (m + 1)) ℂ),
      (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite ∧ IsUnit (finSuccEquiv ℂ m H).leadingCoeff ∧
      IsCoveringMapOn (coordMap G') {z | MvPolynomial.eval z H ≠ 0} := by
  let _ : Algebra (MvPolynomial (Fin (m + 1)) ℂ) A := (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).toAlgebra
  have : Module.Finite (MvPolynomial (Fin (m + 1)) ℂ) A := hG
  obtain ⟨h, hh0, het⟩ := exists_etale_away (MvPolynomial (Fin (m + 1)) ℂ) A
  obtain ⟨T, hT⟩ := NP.exists_noetherPos h hh0
  let G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A := G.comp T.symm.toAlgHom
  have hGH : G' (T h) = G h := by simp [G']
  have hfin : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite := by
    show ((G : MvPolynomial (Fin (m + 1)) ℂ →+* A).comp
      (T.symm.toRingEquiv.toRingHom)).Finite
    exact RingHom.Finite.comp hG T.symm.toRingEquiv.finite
  refine ⟨G', T h, hfin, hT, isCoveringMapOn_coordMap hfin (T h) ?_⟩
  rw [hGH]
  have h1 := RingHom.etale_algebraMap.2 het
  rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin (m + 1)) ℂ) A
    (Localization.Away (algebraMap (MvPolynomial (Fin (m + 1)) ℂ) A h))] at h1
  show (((algebraMap A (Localization.Away (G h))).comp (G : MvPolynomial (Fin (m + 1)) ℂ →+* A)).comp
    (T.symm.toRingEquiv.toRingHom)).Etale
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective T.symm.bijective) h1

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
