/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.AnalyticCovering
import StableAdams.RingTheory.Etale.GenericEtale
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.NoetherPosition
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Curve families in which a closed stratum is finite over the base

The closed stratum `V(J)` has to be finite over the base `ℂ^m` of the curve family
`σ = (x(G x₁), …, x(G x_m))`. A finite `g : ℂ[x₀, …, x_m] → B` with `g N = 0` for some `N` in Noether position in
`x₀` makes `ℂ[x₁, …, x_m] → B` finite (**`finite_rename_succ_of_np`**). `B` is finite over
`ℂ[x₁, …, x_m][x₀]/(N)`, which is finite over `ℂ[x₁, …, x_m]` (`NP.finite_adjoinRoot_np`).

**`exists_curveFam_stratum`**: let `A` be reduced, `G : ℂ[x₀, …, x_m] → A` finite and `J ⊆ A` an ideal containing
`G N` for some `N ≠ 0`. A linear change of coordinates puts `h · N` in Noether position, where `h ≠ 0` cuts out the
étale locus (`exists_etale_away`). The result is a curve family as in `exists_noether_covering`:
`G'` finite, covering off `{H = 0}` with `H` in Noether position. In addition `ℂ[x₁, …, x_m] → A ⧸ J` is finite.
-/

noncomputable section

open MvPolynomial

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {B : Type} [CommRing B] [Algebra ℂ B] {m : ℕ}

lemma aeval_finSuccEquiv_comp (g : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] B) :
    let _ := ((g.comp (rename Fin.succ) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B) : MvPolynomial (Fin m) ℂ →+* B).toAlgebra
    ((Polynomial.aeval (g (X 0))).toRingHom.comp (finSuccEquiv ℂ m).toRingEquiv.toRingHom :
      MvPolynomial (Fin (m + 1)) ℂ →+* B) = (g : MvPolynomial (Fin (m + 1)) ℂ →+* B) := by
  let _ := ((g.comp (rename Fin.succ) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B) : MvPolynomial (Fin m) ℂ →+* B).toAlgebra
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_ringEquiv, finSuccEquiv_apply, eval₂Hom_C]
    rw [Polynomial.aeval_C]
    change g (rename Fin.succ (C r)) = g (C r)
    rw [rename_C]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        AlgEquiv.coe_ringEquiv, finSuccEquiv_X_zero, Polynomial.aeval_X]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        AlgEquiv.coe_ringEquiv, finSuccEquiv_X_succ, Polynomial.aeval_C]
      change g (rename Fin.succ (X j)) = g (X j.succ)
      rw [rename_X]

/-- **A finite map killing a polynomial in Noether position is finite over the hyperplane.** -/
theorem finite_rename_succ_of_np (g : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] B)
    (hg : (g : MvPolynomial (Fin (m + 1)) ℂ →+* B).Finite) (N : MvPolynomial (Fin (m + 1)) ℂ) (hN : g N = 0)
    (hNP : IsUnit (finSuccEquiv ℂ m N).leadingCoeff) :
    ((g.comp (rename Fin.succ) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B) : MvPolynomial (Fin m) ℂ →+* B).Finite := by
  let _ := ((g.comp (rename Fin.succ) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B) : MvPolynomial (Fin m) ℂ →+* B).toAlgebra
  have hev := aeval_finSuccEquiv_comp g
  have hroot : Polynomial.aeval (g (X 0)) (finSuccEquiv ℂ m N) = 0 := by
    have := congrArg (fun φ : MvPolynomial (Fin (m + 1)) ℂ →+* B => φ N) hev
    simp only [RingHom.comp_apply] at this
    exact this.trans hN
  have hroot' : (finSuccEquiv ℂ m N).eval₂ (algebraMap (MvPolynomial (Fin m) ℂ) B) (g (X 0)) = 0 := by
    rw [← Polynomial.aeval_def]; exact hroot
  let L := AdjoinRoot.lift (algebraMap (MvPolynomial (Fin m) ℂ) B) (g (X 0)) hroot'
  have hfac : L.comp ((AdjoinRoot.mk (finSuccEquiv ℂ m N)).comp (finSuccEquiv ℂ m).toRingEquiv.toRingHom) =
      (g : MvPolynomial (Fin (m + 1)) ℂ →+* B) := by
    rw [← hev]
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply]
    rw [AdjoinRoot.lift_mk, ← Polynomial.aeval_def]
    rfl
  have hL : L.Finite := RingHom.Finite.of_comp_finite (hfac ▸ hg)
  have hR : (algebraMap (MvPolynomial (Fin m) ℂ) (AdjoinRoot (finSuccEquiv ℂ m N))).Finite :=
    RingHom.finite_algebraMap.2 (NP.finite_adjoinRoot_np hNP)
  have hc : L.comp (algebraMap (MvPolynomial (Fin m) ℂ) (AdjoinRoot (finSuccEquiv ℂ m N))) =
      ((g.comp (rename Fin.succ) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B) : MvPolynomial (Fin m) ℂ →+* B) := by
    refine RingHom.ext fun x => ?_
    rw [RingHom.comp_apply, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
    rfl
  rw [← hc]
  exact hL.comp hR

variable {A : Type} [CommRing A] [Algebra ℂ A] [IsReduced A]

/-- **A good curve family in which a given closed stratum is finite over the base.** -/
theorem exists_curveFam_stratum (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite) (J : Ideal A) (N : MvPolynomial (Fin (m + 1)) ℂ)
    (hN0 : N ≠ 0) (hNJ : G N ∈ J) :
    ∃ (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) (H : MvPolynomial (Fin (m + 1)) ℂ),
      (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite ∧ IsUnit (finSuccEquiv ℂ m H).leadingCoeff ∧
      IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0} ∧
      ((((Ideal.Quotient.mkₐ ℂ J).comp (G'.comp (rename Fin.succ))) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A ⧸ J) :
        MvPolynomial (Fin m) ℂ →+* A ⧸ J).Finite := by
  let _ : Algebra (MvPolynomial (Fin (m + 1)) ℂ) A := (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).toAlgebra
  have : Module.Finite (MvPolynomial (Fin (m + 1)) ℂ) A := hG
  obtain ⟨h, hh0, het⟩ := exists_etale_away (MvPolynomial (Fin (m + 1)) ℂ) A
  obtain ⟨T, hT⟩ := NP.exists_noetherPos (h * N) (mul_ne_zero hh0 hN0)
  rw [map_mul, map_mul, Polynomial.leadingCoeff_mul] at hT
  have hTh : IsUnit (finSuccEquiv ℂ m (T h)).leadingCoeff := isUnit_of_mul_isUnit_left hT
  have hTN : IsUnit (finSuccEquiv ℂ m (T N)).leadingCoeff := isUnit_of_mul_isUnit_right hT
  let G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A := G.comp T.symm.toAlgHom
  have hGH : ∀ f, G' (T f) = G f := fun f => by simp [G']
  have hfin : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite := by
    show ((G : MvPolynomial (Fin (m + 1)) ℂ →+* A).comp (T.symm.toRingEquiv.toRingHom)).Finite
    exact RingHom.Finite.comp hG T.symm.toRingEquiv.finite
  refine ⟨G', T h, hfin, hTh, isCoveringMapOn_coordMap hfin (T h) ?_, ?_⟩
  · rw [hGH]
    have h1 := RingHom.etale_algebraMap.2 het
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin (m + 1)) ℂ) A
      (Localization.Away (algebraMap (MvPolynomial (Fin (m + 1)) ℂ) A h))] at h1
    show (((algebraMap A (Localization.Away (G h))).comp (G : MvPolynomial (Fin (m + 1)) ℂ →+* A)).comp
      (T.symm.toRingEquiv.toRingHom)).Etale
    exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective T.symm.bijective) h1
  · have hq : (((Ideal.Quotient.mkₐ ℂ J).comp G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A ⧸ J) :
        MvPolynomial (Fin (m + 1)) ℂ →+* A ⧸ J).Finite :=
      RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) hfin
    have := finite_rename_succ_of_np ((Ideal.Quotient.mkₐ ℂ J).comp G') hq (T N)
      (by rw [AlgHom.comp_apply, hGH]; exact Ideal.Quotient.eq_zero_iff_mem.2 hNJ) hTN
    exact this

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
