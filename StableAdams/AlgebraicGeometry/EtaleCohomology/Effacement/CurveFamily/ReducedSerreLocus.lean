/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.FiniteType
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.MixedDimension.DominantSplitting
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.SerreFibration
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.LocalizedBase.NoetherPosition
public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.SerreFibration.CoveringMap
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.MixedDimension.CurveComponents
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.MixedDimension.SerreLocus
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.MixedDimension.SurfaceCurveSplitting
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Quotient
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.MixedDimension.SurfaceCohomologyVanishing
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.DominantSerreLocus
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.LocalizedBase.BaseCoordinateCovering
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Serre locus of a reduced finite family, without Noether position or coordinate change

This file proves that a reduced finite family is a Serre fibration over a dense Zariski open of its
base, for the family itself and in its own coordinates:

* **`exists_meet_poly_prime`**: let `Q` be a prime with `G g' ∈ Q` for some `g' ≠ 0`, and `a ∉ Q`. Then some
  nonzero base polynomial vanishes at the base coordinate of every point of `V(Q)` with `a = 0`. No Noether position:
  the base is localized at `lc_{x₀}(g')` (`locBaseMap_finite`);
* **`exists_meet_poly_nonNP`**: some nonzero base polynomial vanishes below every point lying on both the dominant
  part and the low part (`domI`, `lowJG`, `exists_dom_avoid`);
* **`serre_nonNP`**: for `A` reduced of finite type, `G : ℂ[x₀, y] → A` finite (no dominance hypothesis) and `γ ≠ 0`,
  there is `δ ≠ 0` with `{δ ≠ 0} ⊆ {γ ≠ 0}` such that the full projection `fullProj G {δ ≠ 0}` is a Serre fibration.

Proof of `serre_nonNP`: over `{δ ≠ 0}` the points split into two clopen pieces (`serre_of_clopen`):
* the dominant part, which is Serre by `dom_serre_nonNP` applied to `A ⧸ domI G`
  (`dom_quot_injective`);
* the low part, which is a covering by `exists_base_cover` applied to `A ⧸ lowJG G`, which is killed by `g₀`
  (`exists_lowG_eq`). `serre_of_covering` then makes it Serre.

No component is discarded, and `x₀` and the base map are unchanged.
-/

noncomputable section

open MvPolynomial Topology StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.AlgebraicPermutativeCategories.AffPt StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

lemma lcX_ne_zero {g : MvPolynomial (Fin (m' + 1)) ℂ} (hg : g ≠ 0) : lcX g ≠ 0 := by
  intro h
  apply hg
  have h1 : finSuccEquiv ℂ m' g = 0 := Polynomial.leadingCoeff_eq_zero.1 h
  simpa using congrArg (finSuccEquiv ℂ m').symm h1

/-- **A base polynomial below the points of a component on which a given element vanishes.** -/
theorem exists_meet_poly_prime (G : MvPolynomial (Fin (m' + 1)) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin (m' + 1)) ℂ →+* A).Finite) {Q : Ideal A} [hQ : Q.IsPrime]
    {g' : MvPolynomial (Fin (m' + 1)) ℂ} (hg0 : g' ≠ 0) (hgQ : G g' ∈ Q) {a : A} (haQ : a ∉ Q) :
    ∃ r : MvPolynomial (Fin m') ℂ, r ≠ 0 ∧ ∀ χ : AffPt A, (∀ b ∈ Q, χ b = 0) → χ a = 0 →
      MvPolynomial.eval (fun i : Fin m' => χ (G (X i.succ))) r = 0 := by
  classical
  set GQ : MvPolynomial (Fin (m' + 1)) ℂ →ₐ[ℂ] A ⧸ Q := (Ideal.Quotient.mkₐ ℂ Q).comp G with hGQ
  have hfinQ : (GQ : MvPolynomial (Fin (m' + 1)) ℂ →+* A ⧸ Q).Finite :=
    RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) hG
  have hGQg : GQ g' = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hgQ
  set c := lcX g' with hc
  have hc0 : c ≠ 0 := lcX_ne_zero hg0
  have hev : ∀ (χ : AffPt A) (p : MvPolynomial (Fin m') ℂ),
      χ (G (rename Fin.succ p)) = MvPolynomial.eval (fun i : Fin m' => χ (G (X i.succ))) p := fun χ p => by
    rw [apply_q_eq_eval G χ, MvPolynomial.eval_rename]
    rfl
  by_cases hcQ : baseHomG GQ c = 0
  · refine ⟨c, hc0, fun χ hχQ _ => ?_⟩
    rw [← hev]
    exact hχQ _ (Ideal.Quotient.eq_zero_iff_mem.1 hcQ)
  set f : A ⧸ Q := baseHomG GQ c with hf
  set S' := Localization.Away f
  have hpow : Submonoid.powers f ≤ nonZeroDivisors (A ⧸ Q) := powers_le_nonZeroDivisors_of_noZeroDivisors hcQ
  have : IsDomain S' := IsLocalization.isDomain_localization hpow
  have hinj : Function.Injective (algebraMap (A ⧸ Q) S') := IsLocalization.injective S' hpow
  set α : S' := algebraMap (A ⧸ Q) S' (Ideal.Quotient.mk Q a) with hα
  have hα0 : α ≠ 0 := by
    rw [hα, ← map_zero (algebraMap (A ⧸ Q) S')]
    intro h
    exact haQ (Ideal.Quotient.eq_zero_iff_mem.1 (hinj h))
  set P := Localization.Away c
  have : IsDomain P := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hc0)
  let : Algebra P S' := (locBaseMap GQ c).toAlgebra
  have hfinP := locBaseMap_finite GQ c hfinQ hGQg hc.symm
  have : Module.Finite P S' := hfinP
  have hint : IsIntegral P α := Algebra.IsIntegral.isIntegral α
  have hne := Ideal.comap_ne_bot_of_integral_mem hα0 (Ideal.mem_span_singleton_self α) hint
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hp
  obtain ⟨b, hb⟩ := hp
  obtain ⟨⟨r', ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers c) p
  have hr'0 : r' ≠ 0 := by
    rintro rfl
    exact hp0 (IsLocalization.mk'_zero _)
  refine ⟨r' * c, mul_ne_zero hr'0 hc0, fun χ hχQ hχa => ?_⟩
  rw [map_mul]
  by_cases hχc : χ (G (rename Fin.succ c)) = 0
  · rw [← hev χ c, hχc, mul_zero]
  apply mul_eq_zero_of_left
  set χQ : AffPt (A ⧸ Q) := liftPt Q ⟨χ, hχQ⟩
  have hχQf : χQ f ≠ 0 := hχc
  set χ' : AffPt S' := extendAway f χQ hχQf
  have hres : ∀ s : A ⧸ Q, χ' (algebraMap (A ⧸ Q) S' s) = χQ s := fun s => by
    have := congrArg (fun x : AffPt (A ⧸ Q) => x s) (restrictAway_extendAway f χQ hχQf)
    exact this
  have hspec := IsLocalization.mk'_spec P r' (⟨c ^ k, k, rfl⟩ : Submonoid.powers c)
  have h1 := congrArg (fun z => χ' (locBaseMap GQ c z)) hspec
  simp only [map_mul] at h1
  have h2 : χ' (locBaseMap GQ c (IsLocalization.mk' P r' (⟨c ^ k, k, rfl⟩ : Submonoid.powers c))) = 0 := by
    change χ' (algebraMap P S' _) = 0
    rw [← hb, map_mul, hα, hres]
    change χ' b * χ a = 0
    rw [hχa, mul_zero]
  rw [h2, zero_mul, locBaseMap_algebraMap, hres] at h1
  rw [← hev]
  exact h1.symm

/-- **A base polynomial vanishing where the dominant part meets the low part, without Noether position.** -/
theorem exists_meet_poly_nonNP [IsNoetherianRing A] (G : MvPolynomial (Fin (m' + 1)) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin (m' + 1)) ℂ →+* A).Finite) {g' : MvPolynomial (Fin (m' + 1)) ℂ}
    (hg0 : g' ≠ 0) (hgJ : G g' ∈ lowJG G) :
    ∃ r : MvPolynomial (Fin m') ℂ, r ≠ 0 ∧ ∀ χ : AffPt A, (∀ a ∈ domI G, χ a = 0) →
      (∀ a ∈ lowJG G, χ a = 0) → MvPolynomial.eval (fun i : Fin m' => χ (G (X i.succ))) r = 0 := by
  classical
  obtain ⟨a, haI, haQ⟩ := exists_dom_avoid (G := G)
  have hex : ∀ Q ∈ lowSetG G, ∃ r : MvPolynomial (Fin m') ℂ, r ≠ 0 ∧
      ∀ χ : AffPt A, (∀ b ∈ Q, χ b = 0) → χ a = 0 →
        MvPolynomial.eval (fun i : Fin m' => χ (G (X i.succ))) r = 0 := fun Q hQ => by
    have : Q.IsPrime := (mem_lowSetG.1 hQ).1.1.1
    exact exists_meet_poly_prime G hG hg0 (lowJG_le hQ hgJ) (haQ Q hQ)
  choose! rQ hrQ0 hrQ using hex
  refine ⟨∏ Q ∈ lowSetG G, rQ Q, Finset.prod_ne_zero_iff.2 fun Q hQ => hrQ0 Q hQ, fun χ hχI hχJ => ?_⟩
  have hker : (RingHom.ker (χ : A →+* ℂ)).IsPrime := RingHom.ker_isPrime _
  have hJle : lowJG G ≤ RingHom.ker (χ : A →+* ℂ) := fun b hb => RingHom.mem_ker.2 (hχJ b hb)
  obtain ⟨Q, hQ, hQle⟩ := (Ideal.IsPrime.inf_le' hker).1 hJle
  rw [map_prod]
  exact Finset.prod_eq_zero hQ (hrQ Q hQ χ (fun b hb => RingHom.mem_ker.1 (hQle hb)) (hχI a haI))

/-- **A reduced finite family is a Serre fibration over a dense Zariski open of its own base**, with no dominance
hypothesis, no Noether position and no coordinate change. -/
theorem serre_nonNP [IsReduced A] [Algebra.FiniteType ℂ A] (G : MvPolynomial (Fin (m' + 1)) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin (m' + 1)) ℂ →+* A).Finite) {γ : MvPolynomial (Fin m') ℂ} (hγ : γ ≠ 0) :
    ∃ δ : MvPolynomial (Fin m') ℂ, δ ≠ 0 ∧ (∀ z, MvPolynomial.eval z δ ≠ 0 → MvPolynomial.eval z γ ≠ 0) ∧
      IsSerreFibration (fullProj G {z : Fin m' → ℂ | MvPolynomial.eval z δ ≠ 0}) := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  obtain ⟨g₀, hg₀, hg₀J⟩ := exists_lowG_eq (G := G)
  -- the dominant part
  have hIrad : (domI G).IsRadical := isRadical_finset_inf _ _ fun P hP => (mem_domSet.1 hP).1.1.1
  have : IsReduced (A ⧸ domI G) := (Ideal.isRadical_iff_quotient_reduced _).1 hIrad
  have : Algebra.FiniteType ℂ (A ⧸ domI G) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ _) (Ideal.Quotient.mkₐ_surjective ℂ _)
  -- the low part
  have hJrad : (lowJG G).IsRadical := isRadical_finset_inf _ _ fun P hP => (mem_lowSetG.1 hP).1.1.1
  have : IsReduced (A ⧸ lowJG G) := (Ideal.isRadical_iff_quotient_reduced _).1 hJrad
  set GJ : MvPolynomial (Fin (m' + 1)) ℂ →ₐ[ℂ] A ⧸ lowJG G := (Ideal.Quotient.mkₐ ℂ (lowJG G)).comp G
  obtain ⟨aC, haC0, hcovC⟩ := exists_base_cover GJ (finite_comp_quot G hG (lowJG G))
    (Ideal.Quotient.eq_zero_iff_mem.2 hg₀J) (lcX_ne_zero hg₀)
  obtain ⟨r, hr0, hr⟩ := exists_meet_poly_nonNP G hG hg₀ hg₀J
  set γ' := γ * (aC * lcX g₀) * r
  have hγ'0 : γ' ≠ 0 := mul_ne_zero (mul_ne_zero hγ (mul_ne_zero haC0 (lcX_ne_zero hg₀))) hr0
  obtain ⟨δ, hδ0, hδγ, hSI⟩ := dom_serre_nonNP ((Ideal.Quotient.mkₐ ℂ (domI G)).comp G)
    (finite_comp_quot G hG (domI G)) dom_quot_injective hγ'0
  set O : Set (Fin m' → ℂ) := {z | MvPolynomial.eval z δ ≠ 0} with hOdef
  have hγO : ∀ z ∈ O, MvPolynomial.eval z γ ≠ 0 ∧ MvPolynomial.eval z (aC * lcX g₀) ≠ 0 ∧
      MvPolynomial.eval z r ≠ 0 := fun z hz => by
    have h1 := hδγ z hz
    rw [map_mul, map_mul] at h1
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h1), right_ne_zero_of_mul (left_ne_zero_of_mul h1),
      right_ne_zero_of_mul h1⟩
  refine ⟨δ, hδ0, fun z hz => (hγO z hz).1, ?_⟩
  have hbase : ∀ x : fibX G O, MvPolynomial.eval (fun i : Fin m' => x.1 (G (X i.succ))) δ ≠ 0 :=
    fun x => x.2
  have hdisj : ∀ x : fibX G O, (∀ a ∈ domI G, x.1 a = 0) → ¬ ∀ a ∈ lowJG G, x.1 a = 0 := fun x hI hJ =>
    (hγO _ (hbase x)).2.2 (hr x.1 hI hJ)
  have hcov' : ∀ x : fibX G O, ¬ (∀ a ∈ domI G, x.1 a = 0) → ∀ a ∈ lowJG G, x.1 a = 0 :=
    fun x hI a ha => by
      have : (RingHom.ker (x.1 : A →+* ℂ)).IsPrime := RingHom.ker_isPrime _
      rcases domI_or_lowJG (G := G) (RingHom.ker (x.1 : A →+* ℂ)) with h | h
      · exact absurd (fun b hb => RingHom.mem_ker.1 (h hb)) hI
      · exact RingHom.mem_ker.1 (h ha)
  let E₁ : Set (fibX G O) := {x | ∀ a ∈ domI G, x.1 a = 0}
  have hcl₁ : IsClosed E₁ := by
    have : E₁ = ⋂ a ∈ domI G, {x : fibX G O | x.1 a = 0} := by ext x; simp [E₁]
    rw [this]
    exact isClosed_biInter fun a _ =>
      isClosed_eq ((AffPt.continuous_apply a).comp continuous_subtype_val) continuous_const
  have hcl₂ : IsClosed E₁ᶜ := by
    have : E₁ᶜ = ⋂ a ∈ lowJG G, {x : fibX G O | x.1 a = 0} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h => hcov' x h, fun h hI => hdisj x hI h⟩
    rw [this]
    exact isClosed_biInter fun a _ =>
      isClosed_eq ((AffPt.continuous_apply a).comp continuous_subtype_val) continuous_const
  have hclo : IsClopen E₁ := ⟨hcl₁, isClosed_compl_iff.1 hcl₂⟩
  refine serre_of_clopen (fullProj G O) E₁ hclo ?_ ?_
  · -- the dominant part
    let e₁ : E₁ ≃ₜ fibX ((Ideal.Quotient.mkₐ ℂ (domI G)).comp G) O :=
      { toFun := fun x => ⟨liftPt (domI G) ⟨x.1.1, x.2⟩, x.1.2⟩
        invFun := fun y => ⟨⟨AffPt.comap (Ideal.Quotient.mkₐ ℂ (domI G)) y.1, y.2⟩, comap_mk_mem _ y.1⟩
        left_inv := fun x => rfl
        right_inv := fun y => Subtype.ext ((quotPtHomeo (domI G)).left_inv y.1)
        continuous_toFun := by
          have h1 : Continuous fun x : E₁ => (⟨x.1.1, x.2⟩ : HigherKilling.zeroSet (domI G)) :=
            (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          exact ((quotPtHomeo (domI G)).symm.continuous.comp h1).subtype_mk _
        continuous_invFun :=
          (((AffPt.continuous_comap _).comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
    have heq : (fullProj G O).comp ⟨Subtype.val, continuous_subtype_val⟩ =
        (fullProj ((Ideal.Quotient.mkₐ ℂ (domI G)).comp G) O).comp (e₁ : C(E₁, _)) := by
      ext x; rfl
    rw [heq]
    exact serre_precomp_homeo hSI e₁
  · -- the low part is a covering
    let bJ : AffPt (A ⧸ lowJG G) → (Fin m' → ℂ) := fun y i => coordMap GJ y i.succ
    have hJx : ∀ x : (E₁ᶜ : Set (fibX G O)), ∀ a ∈ lowJG G, x.1.1 a = 0 := fun x => hcov' x.1 x.2
    let e₂ : (E₁ᶜ : Set (fibX G O)) ≃ₜ (bJ ⁻¹' O : Set (AffPt (A ⧸ lowJG G))) :=
      { toFun := fun x => ⟨liftPt (lowJG G) ⟨x.1.1, hJx x⟩, hbase x.1⟩
        invFun := fun y => ⟨⟨AffPt.comap (Ideal.Quotient.mkₐ ℂ (lowJG G)) y.1, y.2⟩,
          fun hI => hdisj _ hI (comap_mk_mem _ y.1)⟩
        left_inv := fun x => rfl
        right_inv := fun y => Subtype.ext ((quotPtHomeo (lowJG G)).left_inv y.1)
        continuous_toFun := by
          have h1 : Continuous fun x : (E₁ᶜ : Set (fibX G O)) =>
              (⟨x.1.1, hJx x⟩ : HigherKilling.zeroSet (lowJG G)) :=
            (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          exact ((quotPtHomeo (lowJG G)).symm.continuous.comp h1).subtype_mk _
        continuous_invFun :=
          (((AffPt.continuous_comap _).comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
    have hcovO : IsCoveringMapOn bJ O := hcovC.mono fun z hz => (hγO z hz).2.1
    have hf : IsCoveringMap fun x : (E₁ᶜ : Set (fibX G O)) => fullProj G O x.1 := by
      have heq : (fun x : (E₁ᶜ : Set (fibX G O)) => fullProj G O x.1) = O.restrictPreimage bJ ∘ e₂ := by
        funext x
        rfl
      rw [heq]
      exact hcovO.isCoveringMap_restrictPreimage.comp_homeomorph e₂
    exact serre_of_covering hf

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
