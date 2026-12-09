module

public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Polynomial.Basic
import StableAdams.Topology.Covering.Proper
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.ConnectedCovering
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.NormalModel
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Algebraization over a basic open from a fibre characteristic polynomial

`exists_alg_of_charP`: let `fA : E → AffPt A` be a finite covering and `σ : E → ℂ` continuous.
Let `P ∈ A[X]` be monic with `P(χ) = ∏_{e ∈ fA⁻¹ χ} (X - σ e)` at every point, and let
`P p₁ + P' q₁ = r`. Then `C = A[1/r][X]/P` is finite étale over `A[1/r]` (a standard étale pair
with `g = 1`). Its points are, compatibly, the restriction of `E` over `{r ≠ 0}`, via `e ↦ (fA e, σ e)`.
-/

noncomputable section

open Set Topology Filter StableAdams.AlgebraicPermutativeCategories Polynomial

namespace StableAdams.EtaleHomotopyType

namespace Artin

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3200000 in
/-- **The finite étale model over `{r ≠ 0}`.** -/
theorem exists_alg_of_charP {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {E : Type} [TopologicalSpace E] (fA : E → AffPt A)
    (hcov : IsCoveringMap fA) (hfin : ∀ z, (fA ⁻¹' {z}).Finite) {σ : E → ℂ} (hσ : Continuous σ)
    {P : A[X]} (hP : P.Monic)
    (hroot : ∀ χ : AffPt A, P.map χ.toRingHom =
      (((hfin χ).toFinset.val.map σ).map fun t => X - Polynomial.C t).prod)
    {r : A} {p₁ q₁ : A[X]} (hpq : P * p₁ + derivative P * q₁ = Polynomial.C r) :
    ∃ (CU : Type) (_ : CommRing CU) (_ : Algebra ℂ CU) (θU : Localization.Away r →ₐ[ℂ] CU),
      θU.toRingHom.Finite ∧ θU.toRingHom.Etale ∧
        ∃ eU : AffPt CU ≃ₜ ↥(fA ⁻¹' {x : AffPt A | x r ≠ 0}),
          ∀ w, fA (eU w).1 = AffPt.restrictAway r (AffPt.comap θU w) := by
  classical
  set Bh := Localization.Away r
  set Pr : Bh[X] := P.map (algebraMap A Bh)
  have hPr : Pr.Monic := hP.map _
  set CU := AdjoinRoot Pr
  let θU : Bh →ₐ[ℂ] CU := IsScalarTower.toAlgHom ℂ Bh CU
  -- finiteness
  have hfinU : Module.Finite Bh CU := (AdjoinRoot.powerBasis' hPr).finite
  -- étaleness
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Bh) r
  set q' : Bh[X] := q₁.map (algebraMap A Bh) * Polynomial.C (↑u⁻¹ : Bh)
  set p' : Bh[X] := p₁.map (algebraMap A Bh) * Polynomial.C (↑u⁻¹ : Bh)
  have hcond : derivative Pr * q' + Pr * p' = 1 ^ 1 := by
    have h := congrArg (Polynomial.map (algebraMap A Bh)) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at h
    rw [← hu] at h
    rw [pow_one, Polynomial.derivative_map]
    have e : (P.map (algebraMap A Bh)) * (p₁.map (algebraMap A Bh)) +
        (derivative P).map (algebraMap A Bh) * (q₁.map (algebraMap A Bh)) =
        Polynomial.C (u : Bh) := h
    calc (derivative P).map (algebraMap A Bh) * q' + Pr * p'
        = ((P.map (algebraMap A Bh)) * (p₁.map (algebraMap A Bh)) +
            (derivative P).map (algebraMap A Bh) * (q₁.map (algebraMap A Bh))) *
              Polynomial.C (↑u⁻¹ : Bh) := by simp only [q', p', Pr]; ring
      _ = 1 := by rw [e, ← Polynomial.C_mul, Units.mul_inv, Polynomial.C_1]
  let SEP : StandardEtalePair Bh := ⟨Pr, hPr, 1, q', p', 1, hcond⟩
  have hloc : IsLocalization.Away (AdjoinRoot.mk Pr (1 : Bh[X])) CU :=
    IsLocalization.away_of_isUnit_of_bijective CU (by rw [map_one]; exact isUnit_one)
      Function.bijective_id
  let e2 : Localization.Away (AdjoinRoot.mk Pr (1 : Bh[X])) ≃ₐ[CU] CU :=
    IsLocalization.algEquiv (Submonoid.powers (AdjoinRoot.mk Pr (1 : Bh[X])))
      (Localization.Away (AdjoinRoot.mk Pr (1 : Bh[X]))) CU
  haveI : Algebra.IsStandardEtale Bh CU :=
    Algebra.IsStandardEtale.of_equiv (SEP.equivAwayAdjoinRoot.trans (e2.restrictScalars Bh))
  have hetU : Algebra.Etale Bh CU := inferInstance
  refine ⟨CU, inferInstance, inferInstance, θU, RingHom.finite_algebraMap.2 hfinU,
    RingHom.etale_algebraMap.2 hetU, ?_⟩
  -- the points over `{r ≠ 0}`
  obtain ⟨hψ, hψr⟩ := AffPt.isOpenEmbedding_restrictAway r
  set Uo : Set (AffPt A) := {x | x r ≠ 0}
  let eψ : AffPt Bh ≃ₜ Uo := hψ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hψr)
  have heψ : ∀ y, (eψ y : AffPt A) = AffPt.restrictAway r y := fun y => rfl
  set EU := fA ⁻¹' Uo
  let ψ : EU → AffPt Bh := fun e => eψ.symm ⟨fA e.1, e.2⟩
  have hψe : ∀ e : EU, AffPt.restrictAway r (ψ e) = fA e.1 := fun e => by
    rw [← heψ]; simp [ψ]
  have hψc : Continuous ψ :=
    eψ.symm.continuous.comp ((hcov.continuous.comp continuous_subtype_val).subtype_mk _)
  have hcomp : ∀ y : AffPt Bh, (y : Bh →ₐ[ℂ] ℂ).toRingHom.comp (algebraMap A Bh) =
      (AffPt.restrictAway r y : A →ₐ[ℂ] ℂ).toRingHom := fun y => by
    ext a; rfl
  have heval : ∀ (y : AffPt Bh) (t : ℂ), Polynomial.eval₂ (y : Bh →ₐ[ℂ] ℂ).toRingHom t Pr =
      Polynomial.eval t (P.map (AffPt.restrictAway r y : A →ₐ[ℂ] ℂ).toRingHom) := fun y t => by
    rw [Polynomial.eval₂_map, hcomp, Polynomial.eval_map]
  have hprod_eval : ∀ (χ : AffPt A) (t : ℂ), Polynomial.eval t (P.map (χ : A →ₐ[ℂ] ℂ).toRingHom) =
      (((hfin χ).toFinset.val.map σ).map fun s => t - s).prod := fun χ t => by
    rw [hroot χ, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun s _ => ?_
    simp
  have hroot' : ∀ e : EU, Polynomial.eval₂ (ψ e : Bh →ₐ[ℂ] ℂ).toRingHom (σ e.1) Pr = 0 := by
    intro e
    rw [heval, hψe, hprod_eval]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨σ e.1, Multiset.mem_map.2 ⟨e.1, ?_, rfl⟩,
      sub_self _⟩)
    simp
  let F : EU → AffPt CU := fun e =>
    { toRingHom := AdjoinRoot.lift (ψ e : Bh →ₐ[ℂ] ℂ).toRingHom (σ e.1) (hroot' e)
      commutes' := fun c => by
        change AdjoinRoot.lift _ _ _ (AdjoinRoot.of Pr (algebraMap ℂ Bh c)) = c
        rw [AdjoinRoot.lift_of]
        exact (ψ e).commutes c }
  have hFθ : ∀ e, AffPt.comap θU (F e) = ψ e := fun e => by
    refine AlgHom.ext fun b => ?_
    change AdjoinRoot.lift (ψ e : Bh →ₐ[ℂ] ℂ).toRingHom (σ e.1) (hroot' e) (AdjoinRoot.of Pr b) = _
    rw [AdjoinRoot.lift_of]
    rfl
  have hFr : ∀ e, F e (AdjoinRoot.root Pr) = σ e.1 := fun e => AdjoinRoot.lift_root (hroot' e)
  -- continuity
  have hFc : Continuous F := by
    rw [AffPt.continuous_iff]
    intro c
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective c
    have e : (fun x => F x (AdjoinRoot.mk Pr g)) =
        fun x => g.eval₂ (ψ x : Bh →ₐ[ℂ] ℂ).toRingHom (σ x.1) :=
      funext fun x => AdjoinRoot.lift_mk (hroot' x) g
    rw [e]
    simp only [Polynomial.eval₂_eq_sum_range]
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((AffPt.continuous_apply (g.coeff i)).comp hψc).mul ((hσ.comp continuous_subtype_val).pow i)
  -- separability and injectivity
  have hsep : ∀ χ : AffPt A, χ r ≠ 0 → (P.map (χ : A →ₐ[ℂ] ℂ).toRingHom).Separable := by
    intro χ hχ
    have h := congrArg (Polynomial.map (χ : A →ₐ[ℂ] ℂ).toRingHom) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at h
    rw [← Polynomial.derivative_map] at h
    refine ⟨Polynomial.C (χ r)⁻¹ * p₁.map (χ : A →ₐ[ℂ] ℂ).toRingHom,
      Polynomial.C (χ r)⁻¹ * q₁.map (χ : A →ₐ[ℂ] ℂ).toRingHom, ?_⟩
    calc Polynomial.C (χ r)⁻¹ * p₁.map (χ : A →ₐ[ℂ] ℂ).toRingHom * P.map (χ : A →ₐ[ℂ] ℂ).toRingHom +
          Polynomial.C (χ r)⁻¹ * q₁.map (χ : A →ₐ[ℂ] ℂ).toRingHom *
            derivative (P.map (χ : A →ₐ[ℂ] ℂ).toRingHom)
        = Polynomial.C (χ r)⁻¹ * (P.map (χ : A →ₐ[ℂ] ℂ).toRingHom * p₁.map (χ : A →ₐ[ℂ] ℂ).toRingHom +
            derivative (P.map (χ : A →ₐ[ℂ] ℂ).toRingHom) * q₁.map (χ : A →ₐ[ℂ] ℂ).toRingHom) := by ring
      _ = 1 := by
          rw [h, ← Polynomial.C_mul]
          change Polynomial.C ((χ r)⁻¹ * χ r) = 1
          rw [inv_mul_cancel₀ hχ, Polynomial.C_1]
  have hinjfib : ∀ χ : AffPt A, χ r ≠ 0 → ∀ x, fA x = χ → ∀ y, fA y = χ → σ x = σ y → x = y := by
    intro χ hχ x hx y hy hxy
    have h := hsep χ hχ
    rw [hroot χ] at h
    have e : (((hfin χ).toFinset.val.map σ).map fun t => X - Polynomial.C t).prod =
        ∏ i ∈ (hfin χ).toFinset, (X - Polynomial.C (σ i)) := by
      rw [Multiset.map_map]; rfl
    rw [e, separable_prod_X_sub_C_iff'] at h
    exact h x (by simpa using hx) y (by simpa using hy) hxy
  have hFinj : Function.Injective F := fun e e' h => by
    have h1 : ψ e = ψ e' := by rw [← hFθ, ← hFθ, h]
    have h2 : fA e.1 = fA e'.1 := by rw [← hψe, ← hψe, h1]
    have h3 : σ e.1 = σ e'.1 := by rw [← hFr, ← hFr, h]
    exact Subtype.ext (hinjfib (fA e.1) e.2 e.1 rfl e'.1 h2.symm h3)
  -- surjectivity
  have hFsurj : Function.Surjective F := by
    intro w
    set y := AffPt.comap θU w
    set χ := AffPt.restrictAway r y
    have hχ : χ r ≠ 0 := AffPt.restrictAway_ne_zero r y
    set t := w (AdjoinRoot.root Pr)
    have ht : Polynomial.eval₂ (y : Bh →ₐ[ℂ] ℂ).toRingHom t Pr = 0 := by
      have h0 := congrArg w (AdjoinRoot.eval₂_root Pr)
      rw [map_zero, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h0
      exact h0
    rw [heval, hprod_eval] at ht
    obtain ⟨s, hs, hs0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ht)
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hs
    have hxχ : fA x = χ := by simpa using hx
    have hxU : fA x ∈ Uo := by rw [hxχ]; exact hχ
    refine ⟨⟨x, hxU⟩, ?_⟩
    have hψx : ψ ⟨x, hxU⟩ = y := by
      apply eψ.injective
      rw [Homeomorph.apply_symm_apply]
      exact Subtype.ext (by rw [heψ]; exact hxχ)
    apply AlgHom.coe_ringHom_injective
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · refine RingHom.ext fun b => ?_
      change (F ⟨x, hxU⟩) (AdjoinRoot.of Pr b) = w (AdjoinRoot.of Pr b)
      have h1 : (F ⟨x, hxU⟩) (AdjoinRoot.of Pr b) = ψ ⟨x, hxU⟩ b :=
        AdjoinRoot.lift_of (hroot' ⟨x, hxU⟩)
      rw [h1, hψx]
      rfl
    · change (F ⟨x, hxU⟩) (AdjoinRoot.root Pr) = t
      rw [hFr]
      exact (sub_eq_zero.1 hs0).symm
  -- properness
  have : Algebra.FiniteType ℂ Bh := finiteType_away A r
  have : Algebra.FiniteType ℂ CU := Algebra.FiniteType.trans (S := Bh) inferInstance inferInstance
  have : T2Space (AffPt CU) := (locallyCompact_t2_affPt CU).1
  have hprop : IsProperMap (AffPt.comap θU ∘ F) := by
    have e : AffPt.comap θU ∘ F = ψ := funext hFθ
    rw [e]
    have hfP : IsProperMap fA := hcov.isProperMap_of_finite hfin
    have h1 : IsProperMap (Uo.restrictPreimage fA) := hfP.restrictPreimage Uo
    exact IsProperMap.comp (f := Uo.restrictPreimage fA) (g := eψ.symm) eψ.symm.isProperMap h1
  have hFp : IsProperMap F := isProperMap_of_comp_of_t2 hFc (AffPt.continuous_comap θU) hprop
  let Fh : EU ≃ₜ AffPt CU :=
    (Equiv.ofBijective F ⟨hFinj, hFsurj⟩).toHomeomorphOfContinuousClosed hFc hFp.isClosedMap
  refine ⟨Fh.symm, fun w => ?_⟩
  set e := Fh.symm w with he
  have hw : F e = w := Fh.apply_symm_apply w
  rw [← hw, hFθ, hψe]

end Artin

end StableAdams.EtaleHomotopyType
