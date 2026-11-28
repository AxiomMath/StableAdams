module

public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.TwoSidedBar
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Circle.CohomologyRing
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction to the kernel in rational cohomology

Let `π : H →* W` be a continuous homomorphism onto a finite discrete group with a homomorphic
section `s`, and `K = ker π`. For the inclusion `ι : K → H`, the selected bar map
`B ι : singBar K → singBar H` induces on rational homology a surjection which is invariant under
the conjugation action of `W` through `s`, and on rational cohomology an injection
`(B ι)^* : H^n(singBar H; ℚ) → H^n(singBar K; ℚ)` whose image is exactly the `W`-invariant classes.
Both come from the covering transfer of `B(W, H, *) → singBar H` and the Shapiro equivalence.
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification TopologicalSpace Opposite

namespace StableAdams.ConnectiveComplexKTheory

lemma HoMap_eq_homologyMap {K L : SSet.{0}} (f : K ⟶ L) (n : ℕ) (a : HoQ K n) :
    HoMap f n a = (SSet.homologyMap f ratCoeff n).hom a := rfl

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [FirstCountableTopology H] [T2Space H]
variable {W : Type} [Group W] [TopologicalSpace W] [DiscreteTopology W]
variable (π : H →* W) (hπ : Continuous π) (s : W →* H) (hs : ∀ w, π (s w) = w)

/-- The bar map of the inclusion `ker π → H`. -/
abbrev resMap : singBar π.ker ⟶ singBar H := singBarMap π.ker.subtype continuous_subtype_val

theorem shapiroIncl_comp_quotProj :
    (shapiroIncl π hπ).comp (quotProj π hπ) = barFunctor π.ker.subtype continuous_subtype_val :=
  contArrowFunctor_ext rfl rfl

variable [Fintype W]

theorem incl_comp_proj :
    (shapiroIncl π hπ).singNerveMap ≫ (quotSsetIso π hπ).inv ≫ (quotCovering π hπ).q =
      resMap π := by
  change (shapiroIncl π hπ).singNerveMap ≫ (quotProj π hπ).singNerveMap = _
  rw [← ContArrowFunctor.singNerveMap_comp, shapiroIncl_comp_quotProj]
  rfl

theorem shapiroIn_comp_proj (n : ℕ) :
    shapiroIn π hπ n ≫ SSet.homologyMap (quotCovering π hπ).q ratCoeff n =
      SSet.homologyMap (resMap π) ratCoeff n := by
  have h := (SSet.homologyMap_comp (f := (shapiroIncl π hπ).singNerveMap)
    (g := (quotSsetIso π hπ).inv ≫ (quotCovering π hπ).q) (R := ratCoeff) (n := n)).symm.trans
    (congrArg (fun f => SSet.homologyMap f ratCoeff n) (incl_comp_proj π hπ))
  rw [SSet.homologyMap_comp (f := (quotSsetIso π hπ).inv) (g := (quotCovering π hπ).q) (n := n)] at h
  exact h

theorem res_apply_eq (n : ℕ) (x : ratH (singBar π.ker) n) :
    (SSet.homologyMap (resMap π) ratCoeff n).hom x =
      (SSet.homologyMap (quotCovering π hπ).q ratCoeff n).hom ((shapiroIn π hπ n).hom x) := by
  rw [← shapiroIn_comp_proj π hπ n]
  rfl

/-- The transfer followed by the Shapiro retraction is the norm map after restriction. -/
theorem shapiroOut_τ_res (n : ℕ) (x : ratH (singBar π.ker) n) :
    (shapiroOut π hπ s hs n).hom ((cov_τ (quotCovering π hπ) n).hom
      ((SSet.homologyMap (resMap π) ratCoeff n).hom x)) = ∑ σ : W, kerRep π s n σ x := by
  rw [res_apply_eq π hπ, cov_τ_proj_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [shapiroOut_equivariant, shapiroOut_in]

theorem shapiroOut_τ_injective (n : ℕ) :
    Function.Injective fun z : ratH (singBar H) n =>
      (shapiroOut π hπ s hs n).hom ((cov_τ (quotCovering π hπ) n).hom z) := by
  intro a b hab
  have h1 : (cov_τ (quotCovering π hπ) n).hom a = (cov_τ (quotCovering π hπ) n).hom b := by
    have := congrArg (shapiroIn π hπ n).hom hab
    simp only [shapiroIn_out] at this
    exact this
  have h2 := congrArg (SSet.homologyMap (quotCovering π hπ).q ratCoeff n).hom h1
  erw [cov_proj_τ_apply, cov_proj_τ_apply] at h2
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h2

include hπ hs

/-- **Restriction is surjective on rational homology.** -/
theorem res_surjective (n : ℕ) :
    Function.Surjective (SSet.homologyMap (resMap π) ratCoeff n).hom := by
  intro y
  obtain ⟨z, rfl⟩ := cov_proj_surjective (quotCovering π hπ) n y
  refine ⟨(shapiroOut π hπ s hs n).hom z, ?_⟩
  rw [res_apply_eq π hπ, shapiroIn_out]

/-- **Restriction is invariant under the conjugation action on rational homology.** -/
theorem res_kerRep (σ : W) (n : ℕ) (x : ratH (singBar π.ker) n) :
    (SSet.homologyMap (resMap π) ratCoeff n).hom (kerRep π s n σ x) =
      (SSet.homologyMap (resMap π) ratCoeff n).hom x := by
  apply shapiroOut_τ_injective π hπ s hs n
  simp only
  rw [shapiroOut_τ_res, shapiroOut_τ_res]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
  simp only [Equiv.coe_mulRight]
  rw [map_mul]
  rfl

/-! ### Cohomology -/

/-- **Restriction is injective on rational cohomology.** -/
theorem HQmap_res_injective (n : ℕ) : Function.Injective (HQmap (resMap π) n).hom := by
  intro α β hαβ
  refine cohomology_ext_of_pairQ fun a => ?_
  obtain ⟨b, rfl⟩ := res_surjective π hπ s hs n a
  rw [← HoMap_eq_homologyMap, pairQ_push, pairQ_push]
  exact congrArg (fun γ => pairQ γ b) hαβ

/-- The conjugation action on the cohomology of `singBar K`. -/
abbrev kerCoh (σ : W) (n : ℕ) : HQ (singBar π.ker) n ⟶ HQ (singBar π.ker) n :=
  HQmap (singBarMap (kerConj π s σ) (continuous_kerConj π s σ)) n

/-- **Restricted classes are invariant.** -/
theorem kerCoh_res (σ : W) (n : ℕ) (α : HQ (singBar H) n) :
    kerCoh π s σ n (HQmap (resMap π) n α) = HQmap (resMap π) n α := by
  refine cohomology_ext_of_pairQ fun a => ?_
  rw [← pairQ_push, ← pairQ_push, ← pairQ_push]
  exact congrArg (pairQ α) (res_kerRep π hπ s hs σ n a)

/-- **Every invariant class is restricted.** -/
theorem exists_res_eq_of_invariant (n : ℕ) (β : HQ (singBar π.ker) n)
    (hβ : ∀ σ, kerCoh π s σ n β = β) : ∃ α : HQ (singBar H) n, HQmap (resMap π) n α = β := by
  let f : ratH (singBar H) n →ₗ[ℚ] ℚ :=
    (Fintype.card W : ℚ)⁻¹ • ((kronQ _ n β).hom.comp
      ((shapiroOut π hπ s hs n).hom.comp (cov_τ (quotCovering π hπ) n).hom))
  let φ : HoQ (singBar H) n ⟶ QU := ModuleCat.ofHom (X := HoQ (singBar H) n) (Y := QU) f
  refine ⟨(kronQ _ n).symm φ, cohomology_ext_of_pairQ fun b => ?_⟩
  rw [← pairQ_push, pairQ, LinearEquiv.apply_symm_apply]
  change (Fintype.card W : ℚ)⁻¹ * pairQ β ((shapiroOut π hπ s hs n).hom
    ((cov_τ (quotCovering π hπ) n).hom ((SSet.homologyMap (resMap π) ratCoeff n).hom b))) = _
  rw [shapiroOut_τ_res]
  have hsum : pairQ β (∑ σ : W, kerRep π s n σ b) = ∑ σ : W, pairQ β (kerRep π s n σ b) := by
    rw [pairQ, map_sum]; rfl
  have hterm : ∀ σ : W, pairQ β (kerRep π s n σ b) = pairQ β b := fun σ => by
    change pairQ β (HoMap _ n b) = _
    rw [pairQ_push, hβ σ]
  rw [hsum, Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    one_mul]

end StableAdams.ConnectiveComplexKTheory
