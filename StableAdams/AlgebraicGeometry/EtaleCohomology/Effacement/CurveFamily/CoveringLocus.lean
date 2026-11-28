/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.AnalyticCovering
import StableAdams.RingTheory.Etale.GenericEtale
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Generic covering of a finite map into a reduced algebra

* `redIdeal δ`: the radical `√(δ)` of the ideal of a polynomial `δ`; the quotient `ℂ[x] ⧸ √(δ)` is
  reduced (`isReduced_redQuot`);
* **`exists_isCoveringMapOn_coordMap`**: a finite `g : ℂ[x₁, …, x_d] → S` with `S` reduced has
  coordinate map a covering over `{h ≠ 0}` for some `h ≠ 0`. The map is étale after inverting some
  `h ≠ 0` (generic étaleness, `exists_etale_away`), and finite étale maps give coverings
  (`isCoveringMapOn_coordMap`).
-/

noncomputable section

open MvPolynomial StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m' : ℕ} (δ : MvPolynomial (Fin (m' + 1)) ℂ)

/-- The radical of `(δ)`. -/
abbrev redIdeal : Ideal (MvPolynomial (Fin (m' + 1)) ℂ) := (Ideal.span {δ}).radical

instance isReduced_redQuot : IsReduced (MvPolynomial (Fin (m' + 1)) ℂ ⧸ redIdeal δ) :=
  (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)

/-- **Generic covering of a finite map into a reduced algebra.** A finite `g : ℂ[x₁, …, x_d] → S` with `S`
reduced has coordinate map a covering over `{h ≠ 0}` for some `h ≠ 0`. -/
theorem exists_isCoveringMapOn_coordMap {S : Type} [CommRing S] [Algebra ℂ S] [IsReduced S] {d : ℕ}
    (g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] S) (hg : (g : MvPolynomial (Fin d) ℂ →+* S).Finite) :
    ∃ h : MvPolynomial (Fin d) ℂ, h ≠ 0 ∧ IsCoveringMapOn (AffPt.coordMap g) {z | MvPolynomial.eval z h ≠ 0} := by
  let _ : Algebra (MvPolynomial (Fin d) ℂ) S := (g : MvPolynomial (Fin d) ℂ →+* S).toAlgebra
  have : Module.Finite (MvPolynomial (Fin d) ℂ) S := hg
  have : Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) S := Algebra.IsIntegral.of_finite _ _
  obtain ⟨h, hh0, het⟩ := exists_etale_away (MvPolynomial (Fin d) ℂ) S
  refine ⟨h, hh0, isCoveringMapOn_coordMap hg h ?_⟩
  have h1 := RingHom.etale_algebraMap.2 het
  rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin d) ℂ) S
    (Localization.Away (algebraMap (MvPolynomial (Fin d) ℂ) S h))] at h1
  exact h1

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
