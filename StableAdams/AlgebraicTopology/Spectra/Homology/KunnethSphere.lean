module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.Nilpotent
public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.HomologyBoundary
public import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.SphereHomology
public import StableAdams.AlgebraicTopology.Spectra.Homology.KunnethMap
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Homology.KunnethNaturality
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.Flat
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The field Künneth map for the unit and for every canonical sphere

For `k = ZMod p` (every prime `p`, including `p = 2`) and every spectrum `F`:

* **`unit_eq_smul_hunit`**: every class of `H_0(𝕊; k)` is `e(x) • 1` for `unitHomologyEquiv`;
* **`hprod_hunit_bijective`**: `y ↦ 1 × y : H_j(F) → H_k(Q𝕊 ⊗ QF)` is bijective (`hprod_unit_left` and the
  stable equivalence `λ ∘ (q ▷ QF)`);
* **`kunF_unit_bijective`**, **`kunJ_unit_bijective`**: the field Künneth map for `E = 𝕊` is bijective
  in every degree;
* **`kunJ_sph0_bijective`**: for `sph 0` (`sphereW : sph 0 ⟶ 𝕊`);
* **`kunJ_sph_bijective`**: for every canonical sphere `sph q`, `q : ℤ`, through `[Q sph (q+1)] ≅ L ⊗ [Q sph q]`
  in `H` and the suspension `susp`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra TensorProduct MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.FieldKun

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.Spec StableAdams.PLocalPicardGroup.InvertibleSpectra

theorem tensor_subsingleton_left {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Subsingleton M] : Subsingleton (M ⊗[R] N) := by
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ t : M ⊗[R] N, t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul x y => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [h0 a, h0 b]

/-- A direct sum all of whose summands but one vanish. -/
theorem dsum_eq_single {R I : Type*} [CommRing R] [DecidableEq I] {M : I → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] (i0 : I) (h : ∀ i, i ≠ i0 → Subsingleton (M i)) (a : DirectSum I M) :
    a = DirectSum.lof R I M i0 (a i0) := by
  induction a using DirectSum.induction_on with
  | zero => rw [DirectSum.zero_apply, map_zero]
  | of i t =>
    by_cases hi : i = i0
    · subst hi
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · have := h i hi
      rw [Subsingleton.elim t 0, map_zero, DirectSum.zero_apply, map_zero]
  | add x y hx hy =>
    rw [DirectSum.add_apply, map_add, ← hx, ← hy]

theorem lof_bijective_of_single {R I : Type*} [CommRing R] [DecidableEq I] {M : I → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (i0 : I) (h : ∀ i, i ≠ i0 → Subsingleton (M i)) :
    Function.Bijective (DirectSum.lof R I M i0) :=
  ⟨DirectSum.of_injective i0, fun a => ⟨a i0, (dsum_eq_single i0 h a).symm⟩⟩

variable (p : ℕ) [Fact p.Prime]

local notation "k" => ZMod p

/-! ### The unit -/

/-- **`H_0(𝕊; k) ≃+ k` is `k`-linear.** -/
def unitL : H k 0 (𝟙_ SymmetricSpectrum) ≃ₗ[k] k :=
  LinearEquiv.ofBijective ((unitHomologyEquiv k).toAddMonoidHom.toZModLinearMap p) (unitHomologyEquiv k).bijective

theorem unitL_apply (x : H k 0 (𝟙_ SymmetricSpectrum)) : unitL p x = unitHomologyEquiv k x := rfl

theorem unit_eq_smul_hunit (x : H k 0 (𝟙_ SymmetricSpectrum)) : x = unitL p x • Hom.hunit (HA k) := by
  apply (unitL p).injective
  rw [map_smul, unitL_apply (x := Hom.hunit (HA k)), unitHomologyEquiv_hunit, smul_eq_mul, _root_.mul_one]

theorem lamQ_WOmega (F : SymmetricSpectrum) : WOmega (Hom.lamQ (cofRep.obj F)) :=
  WOmega.comp_mem _ _ (whiskerRight_WOmega_of_cof' (cofRep_cofibrant F) _ (q_WOmega _)) (WOmega.of_iso _)

/-- **`y ↦ 1 × y` is bijective.** -/
theorem hprod_hunit_bijective (j n : ℤ) (h : 0 + j = n) (F : SymmetricSpectrum) :
    Function.Bijective (fun y : H k j F => Hom.hprod (HA k) 0 j n h (Hom.hunit (HA k)) y) := by
  obtain rfl : j = n := by omega
  let ψ : H k j (Hom.EF (𝟙_ SymmetricSpectrum) F) → H k j F := fun z =>
    (trueGroups j).map (HA k ◁ Hom.lamQ (cofRep.obj F)) (Hom.wq (HA k) j (𝟙_ SymmetricSpectrum) F z)
  have hψ : Function.Bijective ψ :=
    (Hom.trueGroups_bij _ (whiskerLeft_WOmega_of_cof_arbitrary (HA k)
      (isCof_tensor (cofRep_cofibrant _) (cofRep_cofibrant F)) (cofRep_cofibrant F) _ (lamQ_WOmega F)) j).comp
      (Hom.wq (HA k) j (𝟙_ SymmetricSpectrum) F).bijective
  have hl : ∀ y, ψ (Hom.hprod (HA k) 0 j j h (Hom.hunit (HA k)) y) = y := fun y => Hom.hprod_unit_left (HA k) j y
  refine ⟨fun a b hab => by rw [← hl a, ← hl b]; exact congrArg ψ hab, fun z => ⟨ψ z, hψ.1 ?_⟩⟩
  exact hl (ψ z)

/-- The `k`-linear map `y ↦ 1 × y`. -/
def unitProd (j n : ℤ) (h : 0 + j = n) (F : SymmetricSpectrum) : H k j F →ₗ[k] H k n (Hom.EF (𝟙_ _) F) :=
  (prodT k 0 j n h (𝟙_ SymmetricSpectrum) F).comp (TensorProduct.mk k _ _ (Hom.hunit (HA k)))

theorem unitProd_apply (j n : ℤ) (h : 0 + j = n) (F : SymmetricSpectrum) (y : H k j F) :
    unitProd p j n h F y = Hom.hprod (HA k) 0 j n h (Hom.hunit (HA k)) y := by
  unfold unitProd
  rw [LinearMap.comp_apply, TensorProduct.mk_apply, prodT_tmul]

/-- The summand `i = 0` of the unit Künneth map. -/
theorem kunF_unit_lof0 (n : ℤ) (F : SymmetricSpectrum) :
    (kunF k n (𝟙_ SymmetricSpectrum) F).comp
        (DirectSum.lof k ℤ (fun i => H k i (𝟙_ SymmetricSpectrum) ⊗[k] H k (n - i) F) 0) =
      (unitProd p (n - 0) n (by omega) F).comp
        ((TensorProduct.lid k _).toLinearMap.comp (LinearMap.rTensor _ (unitL p).toLinearMap)) := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  rw [kunF_lof, unitProd_apply]
  conv_lhs => rw [unit_eq_smul_hunit p x]
  rw [← prodT_tmul, ← prodT_tmul, TensorProduct.smul_tmul]

/-- **The field Künneth map for the unit is bijective in every degree.** -/
theorem kunF_unit_bijective (n : ℤ) (F : SymmetricSpectrum) :
    Function.Bijective (kunF k n (𝟙_ SymmetricSpectrum) F) := by
  have hsub : ∀ i, i ≠ 0 → Subsingleton (H k i (𝟙_ SymmetricSpectrum) ⊗[k] H k (n - i) F) := fun i hi => by
    have := unitHomology_subsingleton k i hi
    exact tensor_subsingleton_left
  have hlof := lof_bijective_of_single (R := k) 0 hsub
  have hg : Function.Bijective ((kunF k n (𝟙_ SymmetricSpectrum) F).comp
      (DirectSum.lof k ℤ (fun i => H k i (𝟙_ SymmetricSpectrum) ⊗[k] H k (n - i) F) 0)) := by
    rw [kunF_unit_lof0]
    have hu : Function.Bijective (unitProd p (n - 0) n (by omega) F) := by
      have : (unitProd p (n - 0) n (by omega) F : _ → _) =
          fun y => Hom.hprod (HA k) 0 (n - 0) n (by omega) (Hom.hunit (HA k)) y := by
        funext y; exact unitProd_apply p _ _ _ F y
      rw [this]
      exact hprod_hunit_bijective p (n - 0) n (by omega) F
    exact hu.comp ((TensorProduct.lid k _).bijective.comp (LinearEquiv.rTensor _ (unitL p)).bijective)
  have e : (kunF k n (𝟙_ SymmetricSpectrum) F : _ → _) =
      ((kunF k n (𝟙_ SymmetricSpectrum) F).comp
        (DirectSum.lof k ℤ (fun i => H k i (𝟙_ SymmetricSpectrum) ⊗[k] H k (n - i) F) 0)) ∘
        (Equiv.ofBijective _ hlof).symm := by
    funext a
    simp only [Function.comp_apply, LinearMap.comp_apply]
    exact (congrArg _ ((Equiv.ofBijective _ hlof).apply_symm_apply a)).symm
  rw [e]
  exact hg.comp (Equiv.ofBijective _ hlof).symm.bijective

theorem kunJ_unit_bijective (n : ℤ) (F : SymmetricSpectrum) :
    Function.Bijective (kunJ k n (𝟙_ SymmetricSpectrum) F) :=
  (kunF_bijective_iff_kunJ k n _ F).1 (kunF_unit_bijective p n F)

/-! ### The spheres -/

theorem WOmega_id (X : SymmetricSpectrum) : WOmega (𝟙 X) := WOmega.of_iso (Iso.refl X)

theorem kunJ_sph0_bijective (n : ℤ) (F : SymmetricSpectrum) : Function.Bijective (kunJ k n (sph 0) F) :=
  (kunJ_bijective_iff_of_WOmega k n sphereW (𝟙 F) sphereW_WOmega (WOmega_id F)).2 (kunJ_unit_bijective p n F)

/-- `[Q sph (q+1)] ≅ [Q susp (sph q)]` in `H`. -/
def sphSuspIso (q : ℤ) : ob (Hom.Kq (sph (q + 1))) ≅ ob (Hom.Kq (Hom.susp (sph q))) :=
  qsphIso (q + 1) ≪≫ hoD.θ q ≪≫ whiskerLeftIso hoD.L (qsphIso q).symm ≪≫ (Hom.suspIso (sph q)).symm

theorem kunJ_sph_succ_iff (q : ℤ) (F : SymmetricSpectrum) :
    (∀ n, Function.Bijective (kunJ k n (sph (q + 1)) F)) ↔ ∀ n, Function.Bijective (kunJ k n (sph q) F) := by
  rw [← kunJ_bijective_iff_susp p F (sph q)]
  exact forall_congr' fun n => kunJ_bijective_iff_of_iso p n F (sphSuspIso q)

/-- **The Künneth map for every canonical sphere.** -/
theorem kunJ_sph_bijective (q : ℤ) (F : SymmetricSpectrum) : ∀ n, Function.Bijective (kunJ k n (sph q) F) := by
  induction q using Int.induction_on with
  | zero => exact fun n => kunJ_sph0_bijective p n F
  | succ q ih => exact (kunJ_sph_succ_iff p (q : ℤ) F).2 ih
  | pred q ih =>
    apply (kunJ_sph_succ_iff p (-(q : ℤ) - 1) F).1
    rw [sub_add_cancel]
    exact ih

end StableAdams.ConnectiveComplexKTheory.FieldKun
