/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Tactic.Lemma
import StableAdams.RingTheory.Henselian.FiniteDecomposition

@[expose] public section

/-!
# Local rings finite over henselian local rings are henselian

Let `R` be a henselian local ring and `A` a local ring finite over `R`. Then `A` is henselian
(`henselianLocalRing_of_finite`).

The argument follows Andrew Yang's `HenselianLocalRing.of_finite` in the FLT project
(ImperialCollegeLondon/FLT, commit a3210204ad8876e851e32f73dd97d882bf1ccd0a,
`FLT/HenselianLocalRing/Finite.lean`, Apache 2.0). It is adapted here: the decomposition used is
`exists_decomposition` (proved by idempotent lifting), and the corners of the original are replaced by the
quotients `D ⧸ (1 - e)`. Given a monic `f` and a simple residue root `a₀`, let `D = A[X]/(f)`. The local factor
`D_i` of `D` at `(𝔪, X - a₀)` is finite and free over `A`. The image of the root is `a₀` in `k ⊗ D_i`, so
`D_i` has rank one, and `A → D_i` is bijective. The image of `X` then gives the root.
-/

noncomputable section

open Polynomial IsLocalRing TensorProduct

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

lemma algebraMap_bijective_of_finrank_eq_one {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    [Module.Free A S] [Nontrivial A] (h : Module.finrank A S = 1) : Function.Bijective (algebraMap A S) := by
  let e : A ≃ₗ[A] S := ((Module.basisUnique Unit h).equivFun.trans (LinearEquiv.funUnique Unit A A)).symm
  exact e.algEquivOfRing.bijective

lemma finrank_pos_of_free {A M : Type} [CommRing A] [Nontrivial A] [AddCommGroup M] [Module A M]
    [Module.Free A M] [Module.Finite A M] [Nontrivial M] : 0 < Module.finrank A M := by
  simpa [Module.finrank_eq_card_chooseBasisIndex] using Fintype.card_pos

variable {R : Type} [CommRing R] [HenselianLocalRing R]

set_option maxHeartbeats 1000000 in
/-- **Local rings finite over a henselian local ring are henselian.** -/
theorem henselianLocalRing_of_finite (A : Type) [CommRing A] [Algebra R A] [Module.Finite R A]
    [IsLocalRing A] : HenselianLocalRing A := by
  refine ⟨fun f hf a₀ ha₀ ha₀' => ?_⟩
  have : Module.Finite A (AdjoinRoot f) := hf.finite_adjoinRoot
  have : Module.Free A (AdjoinRoot f) := hf.free_adjoinRoot
  have : Module.Finite R (AdjoinRoot f) := Module.Finite.trans A _
  obtain ⟨m, e, he, hloc⟩ := exists_decomposition R (AdjoinRoot f)
  let κ := ResidueField A
  have hf0 : f.eval₂ (Algebra.ofId A κ : A →+* κ) (algebraMap A κ a₀) = 0 := by
    change f.eval₂ (algebraMap A κ) (algebraMap A κ a₀) = 0
    rw [eval₂_at_apply, ResidueField.algebraMap_eq, residue_eq_zero_iff]
    exact ha₀
  let φ : AdjoinRoot f →ₐ[A] κ := AdjoinRoot.liftAlgHom f (Algebra.ofId A κ) (algebraMap A κ a₀) hf0
  have hφX : φ (AdjoinRoot.root f) = residue A a₀ := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hφmk : ∀ g : A[X], φ (AdjoinRoot.mk f g) = residue A (g.eval a₀) := fun g => by
    rw [AdjoinRoot.liftAlgHom_mk]
    change g.eval₂ (algebraMap A κ) (algebraMap A κ a₀) = _
    rw [eval₂_at_apply]; rfl
  obtain ⟨i, hi⟩ : ∃ i, φ (e i) ≠ 0 := by
    by_contra! H
    have : φ (∑ i, e i) = 0 := by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => H i
    rw [he.complete, map_one] at this
    exact one_ne_zero this
  have hφe : φ (e i) = 1 := by
    have h2 : φ (e i) * φ (e i) = φ (e i) := by rw [← map_mul, (he.idem i).eq]
    exact mul_left_cancel₀ hi (h2.trans (mul_one _).symm)
  set J := Ideal.span {1 - e i} with hJ
  have hJφ : ∀ x ∈ J, φ x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul, map_sub, map_one, hφe, sub_self, mul_zero]
  have : IsLocalRing (AdjoinRoot f ⧸ J) := hloc i
  let φ' : (AdjoinRoot f ⧸ J) →ₐ[A] κ := Ideal.Quotient.liftₐ J φ hJφ
  have hφ' : ∀ x, φ' (Ideal.Quotient.mk J x) = φ x := fun x => rfl
  -- `D_i` is finite free over `A`
  have hbij := he.bijective_pi
  let Ψ : AdjoinRoot f →ₐ[A] ∀ j, AdjoinRoot f ⧸ Ideal.span {1 - e j} :=
    AlgHom.pi fun j => Ideal.Quotient.mkₐ A _
  let ΨE := AlgEquiv.ofBijective Ψ hbij
  let ι : (AdjoinRoot f ⧸ J) →ₗ[A] AdjoinRoot f :=
    ΨE.symm.toLinearMap ∘ₗ LinearMap.single A (fun j => AdjoinRoot f ⧸ Ideal.span {1 - e j}) i
  let s : AdjoinRoot f →ₗ[A] (AdjoinRoot f ⧸ J) := (Ideal.Quotient.mkₐ A J).toLinearMap
  have hsι : s ∘ₗ ι = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    change (ΨE (ΨE.symm (Pi.single i x))) i = x
    rw [AlgEquiv.apply_symm_apply, Pi.single_eq_same]
  have : Module.Projective A (AdjoinRoot f ⧸ J) := Module.Projective.of_split ι s hsι
  have : Module.Finite A (AdjoinRoot f ⧸ J) :=
    Module.Finite.of_surjective s Ideal.Quotient.mk_surjective
  have : Module.Flat A (AdjoinRoot f ⧸ J) := Module.Flat.of_projective
  have : Module.Free A (AdjoinRoot f ⧸ J) := Module.free_of_flat_of_isLocalRing
  -- the root modulo `𝔪`
  set r : AdjoinRoot f ⧸ J := Ideal.Quotient.mk J (AdjoinRoot.root f) with hr
  obtain ⟨gb, hgb⟩ : X - C (residue A a₀) ∣ f.map (residue A) := by
    rw [dvd_iff_isRoot, IsRoot, eval_map, eval₂_at_apply, residue_eq_zero_iff]
    exact ha₀
  obtain ⟨g, rfl⟩ := Polynomial.map_surjective _ residue_surjective gb
  have hev : ∀ p : A[X], residue A (p.eval a₀) = (p.map (residue A)).eval (residue A a₀) := fun p => by
    rw [eval_map, eval₂_at_apply]
  have hga₀ : residue A (g.eval a₀) ≠ 0 := by
    have h1 : residue A ((derivative f).eval a₀) ≠ 0 := (residue_ne_zero_iff_isUnit _).2 ha₀'
    rw [hev] at h1 ⊢
    rw [← derivative_map, hgb, derivative_mul, derivative_sub, derivative_X,
      derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
      add_zero] at h1
    exact h1
  have hmkJ : ∀ h : A[X], Ideal.Quotient.mk J (AdjoinRoot.mk f h) = aeval r h := fun h => by
    rw [hr, show Ideal.Quotient.mk J (AdjoinRoot.root f) = Ideal.Quotient.mkₐ A J (AdjoinRoot.root f) from rfl,
      Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq]
    rfl
  have hfr : aeval r f = 0 := by
    rw [← hmkJ, AdjoinRoot.mk_self, map_zero]
  have hunit : IsUnit (aeval r g) := by
    have hker : (RingHom.ker φ'.toRingHom).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ (fun y => by
        obtain ⟨a, rfl⟩ := residue_surjective y
        exact ⟨algebraMap A _ a, φ'.commutes a⟩)
    have hkm : RingHom.ker φ'.toRingHom = maximalIdeal (AdjoinRoot f ⧸ J) := eq_maximalIdeal hker
    have hval : φ' (aeval r g) = residue A (g.eval a₀) := by
      rw [← hmkJ, hφ', hφmk]
    by_contra hnu
    have : aeval r g ∈ maximalIdeal (AdjoinRoot f ⧸ J) := hnu
    rw [← hkm, RingHom.mem_ker] at this
    exact hga₀ (hval ▸ this)
  let T := κ ⊗[A] (AdjoinRoot f ⧸ J)
  let ρ : T := Algebra.TensorProduct.includeRight r
  have hρ : ∀ p : A[X], aeval ρ p = Algebra.TensorProduct.includeRight (aeval r p) := fun p =>
    Polynomial.aeval_algHom_apply _ _ _
  have hroot : ρ = algebraMap κ T (residue A a₀) := by
    have hgρ : IsUnit (aeval ρ (g.map (residue A))) := by
      rw [← ResidueField.algebraMap_eq, Polynomial.aeval_map_algebraMap, hρ]
      exact hunit.map _
    have hfρ : aeval ρ (f.map (residue A)) = 0 := by
      rw [← ResidueField.algebraMap_eq, Polynomial.aeval_map_algebraMap, hρ, hfr, map_zero]
    rw [hgb, map_mul, map_sub, aeval_X, aeval_C] at hfρ
    exact sub_eq_zero.1 ((hgρ.mul_left_eq_zero).1 hfρ)
  have hR : ∀ x : AdjoinRoot f ⧸ J, Algebra.TensorProduct.includeRight x ∈ (algebraMap κ T).range := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [hmkJ, ← hρ, hroot, ← Polynomial.aeval_map_algebraMap κ, Polynomial.aeval_algebraMap_apply]
    exact ⟨_, rfl⟩
  have hsurjT : Function.Surjective (algebraMap κ T) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul a x =>
      obtain ⟨b, hb⟩ := hR x
      refine ⟨a * b, ?_⟩
      rw [map_mul, hb]
      change algebraMap κ T a * ((1 : κ) ⊗ₜ x) = a ⊗ₜ x
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]⟩
  have hrank : Module.finrank A (AdjoinRoot f ⧸ J) = 1 := by
    apply le_antisymm
    · rw [← Module.finrank_baseChange (R := κ), finrank_le_one_iff]
      refine ⟨1, fun w => ?_⟩
      obtain ⟨c, rfl⟩ := hsurjT w
      exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]⟩
    · exact Nat.one_le_iff_ne_zero.2 finrank_pos_of_free.ne'
  have hb := algebraMap_bijective_of_finrank_eq_one hrank
  obtain ⟨a, ha⟩ := hb.2 r
  have : Nontrivial T := by
    rw [← not_subsingleton_iff_nontrivial, IsLocalRing.subsingleton_tensorProduct,
      not_subsingleton_iff_nontrivial]
    infer_instance
  refine ⟨a, ?_, ?_⟩
  · apply hb.1
    rw [map_zero]
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, ha, hfr]
  · rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    apply (algebraMap κ T).injective
    calc algebraMap κ T (residue A a) = Algebra.TensorProduct.includeRight (algebraMap A _ a) := by
          rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A κ T]; rfl
      _ = ρ := by rw [ha]
      _ = _ := hroot

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
