/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.Analytification.EuclideanChart
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Finiteness.Defs
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.FiniteClosedStratum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The geometry of the bad locus

Let `δ ∈ ℂ[x₁, …, x_{m'+1}]` and put `Z = {δ = 0} ⊆ ℂ^{m'+1}`.

* `zeroSet δ`: the zero locus `Z`; `zeroPtMap`: the points of `ℂ[x] ⧸ (δ)` in coordinates;
* `tailZ`: the map `ν = tail : Z → ℂ^{m'}` dropping `x₁`;
* `zeroBaseMap`, **`zeroBaseMap_finite`**: the algebra map `ℂ[x₂, …] → ℂ[x] ⧸ (δ)` is finite when
  `δ` is in Noether position for `x₁` (`finite_rename_succ_of_np`);
* the points of a polynomial ring form a Hausdorff, weakly locally compact space (instances).
-/

noncomputable section

open MvPolynomial StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m' : ℕ}

section Base

variable (δ : MvPolynomial (Fin (m' + 1)) ℂ)

/-- The zero locus `Z = {δ = 0}`. -/
abbrev zeroSet : Set (Fin (m' + 1) → ℂ) := {z | MvPolynomial.eval z δ = 0}

/-- The points of `ℂ[x] ⧸ (δ)` in coordinates. -/
abbrev zeroPtMap : AffPt (MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {δ}) → (Fin (m' + 1) → ℂ) :=
  Artin.polyPtHomeo (m' + 1) ∘ AffPt.comap (Ideal.Quotient.mkₐ ℂ (Ideal.span {δ}))

/-- The finite map `ν : Z → ℂ^{m'}` dropping `x₁`. -/
abbrev tailZ : zeroSet δ → (Fin m' → ℂ) := fun z => Fin.tail (z : Fin (m' + 1) → ℂ)

/-- The algebra map `ℂ[x₂, …] → ℂ[x] ⧸ (δ)`. -/
abbrev zeroBaseMap : MvPolynomial (Fin m') ℂ →ₐ[ℂ] MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {δ} :=
  (Ideal.Quotient.mkₐ ℂ (Ideal.span {δ})).comp (rename Fin.succ)

theorem zeroBaseMap_finite (hδ : IsUnit (finSuccEquiv ℂ m' δ).leadingCoeff) :
    ((zeroBaseMap δ : MvPolynomial (Fin m') ℂ →ₐ[ℂ] MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {δ}) :
      MvPolynomial (Fin m') ℂ →+* MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {δ}).Finite :=
  finite_rename_succ_of_np _ (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) δ
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self δ)) hδ

instance t2Space_affPtPoly : T2Space (AffPt (MvPolynomial (Fin m') ℂ)) := (Artin.polyPtHomeo m').symm.t2Space

instance weaklyLocallyCompactSpace_affPtPoly : WeaklyLocallyCompactSpace (AffPt (MvPolynomial (Fin m') ℂ)) :=
  (Artin.polyPtHomeo m').isClosedEmbedding.weaklyLocallyCompactSpace

end Base

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
