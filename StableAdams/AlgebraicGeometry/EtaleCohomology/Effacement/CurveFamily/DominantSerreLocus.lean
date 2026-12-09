/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.SerreFibration
public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.MvPolynomial
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.GenusZeroNeighborhood
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Normalization.BirationalExtension
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.PiAlgebra
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Normalization.UnibranchDenseCover
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Normalization.ReducedAlgebra
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.ReducedSurface
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.CoveringLocus
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.BaseCoordinateChangeCovering
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.BranchPointSeparation
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.SquarefreeHypersurface
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Serre locus of a dominant reduced finite family without a coordinate change

Let `A` be a reduced finite-type `ℂ`-algebra and `G : ℂ[x₀, y] → A` finite and injective on every component.
This file gives a Serre locus for `G` itself, with no coordinate change moving the base map:

* **`dom_serre_nonNP`**: for every nonzero base polynomial `γ` there is `δ ≠ 0` with `{δ ≠ 0} ⊆ {γ ≠ 0}` such that the
  full projection `fullProj G {δ ≠ 0}` (base map `σ`, curve coordinate `x₀` unchanged) is a Serre fibration.

The proof applies `serre_red` to the normalization `B = ∏ NormComp P` (`reduced_normalization`). Its
inputs are:

* the covering hypersurface: `exists_isCoveringMapOn_coordMap` gives `h ≠ 0` off which `coordMap G` is a
  covering. Then `exists_sqfree_cover` applied to `h · e₀`, where `e₀` is the conductor element, gives one
  squarefree `H` with `lc_{x₀} · discX ≠ 0` and `V(h · e₀) ⊆ V(H)`;
* `hcovB`: `cover_comp_pt`;
* `hidB`: `comap_injOn_conductor` with the conductor;
* `hGHB`: the nonzerodivisor property of `reduced_normalization`;
* `hD`/`hDfin`: `hyperD_disc_data`, shrunk with `restrictBase_mono_cov`/`_fin`;
* `hsepA`: `exists_sepA_nonNP`.

No Noether position and no coordinate change is used.
-/

noncomputable section

open MvPolynomial Topology StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.AlgebraicPermutativeCategories.AffPt StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

omit [CommRing A] [Algebra ℂ A] in
/-- Coordinates of a point after composing the family with an algebra map. -/
lemma coordMap_comp_comap {n : ℕ} {B C : Type} [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    (φ : B →ₐ[ℂ] C) (G : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) (x : AffPt C) :
    coordMap (φ.comp G) x = coordMap G (AffPt.comap φ x) := rfl

omit [CommRing A] [Algebra ℂ A] in
/-- Evaluation of a pulled-back point. -/
lemma comap_apply_eq {B C : Type} [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    (φ : B →ₐ[ℂ] C) (x : AffPt C) (b : B) : AffPt.comap φ x b = x (φ b) := rfl

/-- **A dominant reduced finite family is a Serre fibration over a dense Zariski open of its own base, with no
coordinate change.** -/
theorem dom_serre_nonNP [IsReduced A] [Algebra.FiniteType ℂ A] (G : MvPolynomial (Fin (m' + 1)) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin (m' + 1)) ℂ →+* A).Finite)
    (hdom : ∀ P : minimalPrimes A, Function.Injective ((Ideal.Quotient.mkₐ ℂ P.1).comp G))
    {γ : MvPolynomial (Fin m') ℂ} (hγ : γ ≠ 0) :
    ∃ δ : MvPolynomial (Fin m') ℂ, δ ≠ 0 ∧ (∀ z, MvPolynomial.eval z δ ≠ 0 → MvPolynomial.eval z γ ≠ 0) ∧
      IsSerreFibration (fullProj G {z : Fin m' → ℂ | MvPolynomial.eval z δ ≠ 0}) := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : Fintype (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  obtain ⟨hinjφ, hfinφ, hfinB, hnz, d, -, hcond, e₀, he₀, hpt⟩ := reduced_normalization G hG hdom
  have : Algebra.FiniteType ℂ (∀ P : minimalPrimes A, NormComp P) := by
    have heq : algebraMap ℂ (∀ P : minimalPrimes A, NormComp P) =
        (redNorm (A := A) : A →+* ∀ P : minimalPrimes A, NormComp P).comp (algebraMap ℂ A) :=
      RingHom.ext fun r => ((redNorm (A := A)).commutes r).symm
    have h1 : (algebraMap ℂ (∀ P : minimalPrimes A, NormComp P)).FiniteType := by
      rw [heq]
      exact hfinφ.to_finiteType.comp (RingHom.finiteType_algebraMap.2 inferInstance)
    exact RingHom.finiteType_algebraMap.1 h1
  have hB : UnibranchDense (∀ P : minimalPrimes A, NormComp P) :=
    unibranchDense_pi _ fun P => by
      have := hfinB P
      have : Algebra.FiniteType ℂ (NormComp P) :=
        Algebra.FiniteType.trans (S := Comp P) inferInstance inferInstance
      exact unibranchDense_of_normal (NormComp P)
  -- the covering hypersurface
  obtain ⟨h, hh0, hcovA⟩ := StableAdams.EtaleHomotopyType.ConstructibleEffacement.exists_isCoveringMapOn_coordMap G hG
  obtain ⟨H, hH0, hsq, hld, hsub⟩ := exists_sqfree_cover (h * e₀) (mul_ne_zero hh0 he₀)
  have hHne : ∀ z, MvPolynomial.eval z H ≠ 0 → MvPolynomial.eval z h ≠ 0 ∧ MvPolynomial.eval z e₀ ≠ 0 :=
    fun z hz => by
      have h2 : MvPolynomial.eval z (h * e₀) ≠ 0 := fun h0 => hz (hsub z h0)
      rw [map_mul] at h2
      exact ⟨left_ne_zero_of_mul h2, right_ne_zero_of_mul h2⟩
  have hsO : IsOpen {z : Fin (m' + 1) → ℂ | MvPolynomial.eval z H ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have hcovH : IsCoveringMapOn (coordMap G) {z | MvPolynomial.eval z H ≠ 0} :=
    hcovA.mono fun z hz => (hHne z hz).1
  have hcovB := cover_comp_pt G redNorm hinjφ hfinφ hcond hpt hsO (fun z hz => (hHne z hz).2) hcovH
  have hGHB := hnz H hH0
  -- base separation and the base open
  obtain ⟨δs, hδs0, hδsld, hsep⟩ := exists_sepA_nonNP G hG hH0 hsq hld
  refine ⟨δs * γ, mul_ne_zero hδs0 hγ, fun z hz => ?_, ?_⟩
  · rw [map_mul] at hz; exact right_ne_zero_of_mul hz
  have hOsub : {z : Fin m' → ℂ | MvPolynomial.eval z (δs * γ) ≠ 0} ⊆
      {z | MvPolynomial.eval z (lcX H * discX H) ≠ 0} := fun z (hz : MvPolynomial.eval z (δs * γ) ≠ 0) => by
    rw [map_mul] at hz
    exact hδsld z (left_ne_zero_of_mul hz)
  obtain ⟨-, hcov₁, hfin₁⟩ := hyperD_disc_data H
  exact serre_red _ hB G hG redNorm hinjφ hfinφ hcovB hGHB
    (fun x x' hxx hx => by
      rw [coordMap_comp_comap] at hx
      have he := (hHne _ hx).2
      rw [eval_coordMap] at he
      have hd := hpt _ he
      rw [comap_apply_eq] at hd
      exact comap_injOn_conductor (B := ∀ P : minimalPrimes A, NormComp P) redNorm hcond hxx hd)
    (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
    (restrictBase_mono_cov hOsub hcov₁) (restrictBase_mono_fin hOsub hfin₁)
    (fun x hx hxO => hsep x hx (by
      have hxO' : MvPolynomial.eval (fun i : Fin m' => coordMap G x i.succ) (δs * γ) ≠ 0 := hxO
      rw [map_mul] at hxO'
      exact left_ne_zero_of_mul hxO'))

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
