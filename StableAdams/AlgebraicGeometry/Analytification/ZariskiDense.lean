module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FormallyUnramified
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.NonvanishingDense
import StableAdams.RingTheory.Etale.FiberCount.GenericEtaleDomain
import StableAdams.RingTheory.IntegralClosure.NormalizationFinite
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Zariski-dense opens are dense in the analytic topology

**`dense_ne_zero`**: let `B` be a domain of finite type over `ℂ` and `h ∈ B` nonzero. Then
`{y ∈ AffPt B | y h ≠ 0}` is dense in `AffPt B`.

Proof, for `x` with `x h = 0`:
* take a Noether normalization `P = ℂ[x₁, …, xₛ] → B`, and let `h` divide a nonzero `p ∈ P`;
* choose a complex line `ℓ` through the image `a` of `x`, not contained in `{p = 0}`;
* going down along `P → B` gives a prime `Q ⊆ ker x` over the prime of `ℓ`. Then `B ⧸ Q` is a
  curve, finite over `ℂ[t] ≅ P ⧸ I_ℓ`, through `x`, with `h ≠ 0` on it;
* density on the normalization of `B ⧸ Q` (`dense_ne_zero_normalCurve`), pushed forward to `B`.
-/

noncomputable section

open Set Topology Filter Polynomial StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

attribute [local instance] FractionRing.liftAlgebra

/-- Two points with the same kernel agree. -/
lemma affPt_eq_of_ker_le {D : Type*} [CommRing D] [Algebra ℂ D] {χ ψ : AffPt D}
    (h : RingHom.ker χ ≤ RingHom.ker ψ) : χ = ψ := by
  ext d
  have : d - algebraMap ℂ D (χ d) ∈ RingHom.ker χ := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  have h2 := h this
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at h2
  exact h2.symm

/-- **Points lift along injective integral maps.** -/
theorem exists_affPt_lift {D N : Type*} [CommRing D] [Algebra ℂ D] [CommRing N] [Algebra ℂ N]
    [Algebra D N] [IsScalarTower ℂ D N] [Algebra.IsIntegral D N] [Algebra.FiniteType ℂ N]
    (hinj : Function.Injective (algebraMap D N)) (x : AffPt D) :
    ∃ χ : AffPt N, AffPt.comap (IsScalarTower.toAlgHom ℂ D N) χ = x := by
  have hm : (RingHom.ker x).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap ℂ D c, by simp⟩
  obtain ⟨M, hM, hMc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := N) (RingHom.ker x)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  obtain ⟨χ, hχ⟩ := exists_algHom_ker_eq M
  refine ⟨χ, (affPt_eq_of_ker_le fun d hd => ?_).symm⟩
  rw [← hMc, Ideal.mem_comap, ← hχ] at hd
  exact hd

variable {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **Zariski-dense opens are dense in the analytic topology.** -/
theorem dense_ne_zero {h : B} (hh : h ≠ 0) : Dense {y : AffPt B | y h ≠ 0} := by
  classical
  intro x
  by_cases hx : x h ≠ 0
  · exact subset_closure hx
  push Not at hx
  obtain ⟨s, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg ℂ B
  let P := MvPolynomial (Fin s) ℂ
  let _ : Algebra P B := g.toRingHom.toAlgebra
  have : IsScalarTower ℂ P B := IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have : Module.Finite P B := hgfin
  have : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective P B).2 hginj
  obtain ⟨b, p, hp, hhb⟩ := exists_mul_eq_base hh (Algebra.IsIntegral.isIntegral (R := P) h)
  let a : Fin s → ℂ := fun i => x (g (MvPolynomial.X i))
  have hxg : ∀ q : P, x (algebraMap P B q) = MvPolynomial.eval a q := by
    intro q
    have : (x.comp g) = MvPolynomial.aeval a := MvPolynomial.algHom_ext fun i => by
      simp [a]
    have h1 := congrArg (fun φ : P →ₐ[ℂ] ℂ => φ q) this
    simp only [AlgHom.coe_comp, Function.comp_apply] at h1
    exact h1
  have hpa : MvPolynomial.eval a p = 0 := by
    rw [← hxg, ← hhb, map_mul, hx, zero_mul]
  obtain ⟨a', ha'⟩ : ∃ a' : Fin s → ℂ, MvPolynomial.eval a' p ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hp (MvPolynomial.funext fun y => by simpa using hcon y)
  set v : Fin s → ℂ := a' - a
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : a' = a := funext fun i => sub_eq_zero.1 (hcon i)
    exact ha' (this ▸ hpa)
  -- the line through `a` in direction `v`
  let lam : P →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have hlam0 : ∀ q : P, (lam q).eval 0 = MvPolynomial.eval a q := by
    intro q
    have : (Polynomial.aeval (0 : ℂ)).comp lam = MvPolynomial.aeval a := MvPolynomial.algHom_ext fun i => by
      simp [lam]
    have h1 := congrArg (fun φ : P →ₐ[ℂ] ℂ => φ q) this
    simp only [AlgHom.coe_comp, Function.comp_apply, Polynomial.coe_aeval_eq_eval] at h1
    exact h1
  have hlam1 : ∀ q : P, (lam q).eval 1 = MvPolynomial.eval a' q := by
    intro q
    have : (Polynomial.aeval (1 : ℂ)).comp lam = MvPolynomial.aeval a' := MvPolynomial.algHom_ext fun i => by
      simp [lam, v]
    have h1 := congrArg (fun φ : P →ₐ[ℂ] ℂ => φ q) this
    simp only [AlgHom.coe_comp, Function.comp_apply, Polynomial.coe_aeval_eq_eval] at h1
    exact h1
  have hlamsurj : Function.Surjective lam := by
    have hX : Polynomial.X ∈ lam.range := by
      refine ⟨(MvPolynomial.X i₀ - MvPolynomial.C (a i₀)) * MvPolynomial.C (v i₀)⁻¹, ?_⟩
      change lam _ = _
      rw [map_mul, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      change (Polynomial.C (a i₀) + Polynomial.C (v i₀) * Polynomial.X - Polynomial.C (a i₀)) *
        Polynomial.C (v i₀)⁻¹ = Polynomial.X
      rw [add_sub_cancel_left, mul_comm, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hi₀,
        Polynomial.C_1, one_mul]
    intro r
    have : lam.range = ⊤ := by
      rw [eq_top_iff, ← Polynomial.adjoin_X, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact hX
    have hr : r ∈ lam.range := this ▸ Algebra.mem_top
    exact hr
  let I : Ideal P := RingHom.ker lam
  have : I.IsPrime := RingHom.ker_isPrime _
  let Qx : Ideal B := RingHom.ker x
  have : Qx.IsPrime := RingHom.ker_isPrime _
  have hIle : I ≤ Qx.under P := by
    intro q hq
    change x (algebraMap P B q) = 0
    rw [hxg, ← hlam0]
    have : lam q = 0 := hq
    rw [this, Polynomial.eval_zero]
  have : Qx.LiesOver (Qx.under P) := ⟨rfl⟩
  obtain ⟨Q, hQle, hQp, hQo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := I) (q := Qx.under P) Qx hIle
  have hQI : Q.under P = I := hQo.over.symm
  -- the curve `D = B ⧸ Q`
  let D := B ⧸ Q
  have : IsDomain D := Ideal.Quotient.isDomain Q
  let e : (P ⧸ I) ≃ₐ[ℂ] ℂ[X] := Ideal.quotientKerAlgEquivOfSurjective hlamsurj
  have hIQ : I ≤ Q.comap (algebraMap P B) := by rw [← hQI]
  let j : (P ⧸ I) →ₐ[ℂ] D := Ideal.quotientMapₐ Q (IsScalarTower.toAlgHom ℂ P B) hIQ
  have hjinj : Function.Injective j := Ideal.quotientMap_injective' (H := hIQ) (le_of_eq hQI)
  let ψ : ℂ[X] →ₐ[ℂ] D := j.comp e.symm.toAlgHom
  have hψinj : Function.Injective ψ := hjinj.comp e.symm.injective
  have hψlam : ∀ q : P, ψ (lam q) = Ideal.Quotient.mk Q (algebraMap P B q) := by
    intro q
    change j (e.symm (lam q)) = _
    have : e.symm (lam q) = Ideal.Quotient.mk I q := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    rw [this]; rfl
  let _ : Algebra ℂ[X] D := ψ.toRingHom.toAlgebra
  have : IsScalarTower ℂ ℂ[X] D := IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
  have hfinD : Module.Finite ℂ[X] D := by
    have h1 : (algebraMap P D).Finite := by
      have : (algebraMap P D) = (Ideal.Quotient.mk Q).comp (algebraMap P B) := rfl
      rw [this]
      exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp
        (RingHom.finite_algebraMap.2 inferInstance)
    have h2 : (algebraMap P D) = (algebraMap ℂ[X] D).comp lam.toRingHom := by
      exact RingHom.ext fun q => (hψlam q).symm
    rw [h2] at h1
    exact RingHom.finite_algebraMap.1 (RingHom.Finite.of_comp_finite h1)
  have hDinj : Function.Injective (algebraMap ℂ[X] D) := hψinj
  -- the normalization of `D`
  have : Algebra.FiniteType ℂ D := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  let L := FractionRing D
  let N := integralClosure D L
  have : Module.Finite D N := finite_integralClosure_fractionRing ℂ D
  have : IsIntegrallyClosed N := integralClosure.isIntegrallyClosedOfFiniteExtension L
  have : Module.Finite ℂ[X] N := Module.Finite.trans D N
  have hNinjD : Function.Injective (algebraMap D N) := fun y z hyz =>
    IsFractionRing.injective D L (congrArg Subtype.val hyz)
  have hNinj : Function.Injective (algebraMap ℂ[X] N) := by
    rw [IsScalarTower.algebraMap_eq ℂ[X] D N]; exact hNinjD.comp hDinj
  set hD := Ideal.Quotient.mk Q h
  have hhD : hD ≠ 0 := by
    intro h0
    have hmem : h ∈ Q := Ideal.Quotient.eq_zero_iff_mem.1 h0
    have : algebraMap P B p ∈ Q := hhb ▸ Q.mul_mem_right b hmem
    have hpI : p ∈ I := by rw [← hQI]; exact this
    apply ha'
    rw [← hlam1]
    have : lam p = 0 := hpI
    rw [this, Polynomial.eval_zero]
  have haN : algebraMap D N hD ≠ 0 := fun h0 => hhD (hNinjD (h0.trans (map_zero _).symm))
  have hdense := dense_ne_zero_normalCurve (A := N) hNinj haN
  -- push forward
  let xD : AffPt D := Ideal.Quotient.liftₐ Q x fun q hq => hQle hq
  have hxD : AffPt.comap (IsScalarTower.toAlgHom ℂ B D) xD = x := by
    ext c; rfl
  have : Algebra.IsIntegral D N := inferInstance
  have : Algebra.FiniteType ℂ N := Algebra.FiniteType.trans (S := D) inferInstance inferInstance
  obtain ⟨χ₀, hχ₀⟩ := exists_affPt_lift hNinjD xD
  let F : AffPt N → AffPt B :=
    AffPt.comap ((IsScalarTower.toAlgHom ℂ D N).comp (IsScalarTower.toAlgHom ℂ B D))
  have hF : Continuous F := AffPt.continuous_comap _
  have hFχ : F χ₀ = x := by
    rw [← hxD, ← hχ₀]; rfl
  rw [← hFχ]
  refine map_mem_closure hF (hdense χ₀) fun χ hχ => ?_
  exact hχ

end Artin

end StableAdams.EtaleHomotopyType
