module

public import StableAdams.AlgebraicTopology.Spectra.Homology.KunnethMap
public import Mathlib.Algebra.Module.ZMod
public import StableAdams.AlgebraicTopology.Spectra.FiniteCell.HomologyBoundaryAdditive
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.BoundaryNaturality
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.Flat
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The field Künneth map against maps and boundaries of the stable homotopy category

For `k = ZMod p`, `K = Hk`, `M = [QK]`, `N = [QF]`:

* **`rhoE`**: `H_n(QE ⊗ QF; k) ≃+ π_n(M ⊗ ([QE] ⊗ N))` (`wq` and `clsT`), with
  **`rhoE_hprod`**: `ρ(x × y) = ΨH_*(hat x × hat y)` (`hprod_eq`);
* **`hH φ`**, **`hEF φ`**: the maps induced by an arbitrary `H`-morphism `φ : [QX] ⟶ [QY]`, `k`-linear; functorial;
  `hH (qmap f) = hmapA f`;
* **`kunJ_hH_natural`**: the Künneth map is natural for all `H`-morphisms in the first variable;
* **`kunJ_bijective_of_retract`**, **`kunJ_bijective_iff_of_iso`**: bijectivity passes to `H`-retracts and along
  `H`-isomorphisms;
* **`kunJ_bdry_square`**: for an arbitrary boundary `δ : [QE'] ⟶ L ⊗ [QE]`, the Künneth map intertwines
  `hbdry δ ⊗ 1` with `ρ⁻¹ ∘ bdryM (δ ▷ N ≫ α) ∘ ρ` (`hprod_bdry`);
* **`kunJ_bijective_iff_of_bdry_iso`**: for `δ` an isomorphism, bijectivity in all degrees for `E` and `E'` agree;
  in particular for the suspension `susp E` (`suspIso`).
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra TensorProduct MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.FieldKun

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.Spec StableAdams.PLocalPicardGroup.InvertibleSpectra

section Rho

variable (A : Type) [CommRing A]

/-- `clsT` as an additive equivalence. -/
def clsTE (n : ℤ) (E F : SymmetricSpectrum) :
    piH n (ob (Hom.Kq (HA A)) ⊗ (ob (Hom.Kq E) ⊗ ob (Hom.Kq F))) ≃+
      ((trueGroups n).obj (HA A ⊗ Hom.EF E F) : Type) :=
  ((pE n (whiskerLeftIso (ob (Hom.Kq (HA A))) (μI (Hom.Kq E) (Hom.Kq F)) ≪≫
      μI (Hom.Kq (HA A)) (Hom.EFc E F))).trans (Φ0 n (Hom.Kq (HA A) ⊗ Hom.EFc E F))).trans
    (AddEquiv.ofBijective ((trueGroups n).map (cofRepπ.app (HA A) ▷ Hom.EF E F)).hom
      (Hom.trueGroups_bij _ (whiskerRight_WOmega_of_cof' (isCof_tensor (cofRep_cofibrant E) (cofRep_cofibrant F)) _
        (q_WOmega (HA A))) n))

theorem clsTE_apply (n : ℤ) {E F : SymmetricSpectrum} (w : piH n (ob (Hom.Kq (HA A)) ⊗ (ob (Hom.Kq E) ⊗ ob (Hom.Kq F)))) :
    clsTE A n E F w = Hom.clsT (HA A) n E F w := rfl

theorem clsTE_symm (n : ℤ) {E F : SymmetricSpectrum} (z : ((trueGroups n).obj (HA A ⊗ Hom.EF E F) : Type)) :
    (clsTE A n E F).symm z = Hom.clsTInv (HA A) n E F z := by
  apply (clsTE A n E F).injective
  rw [AddEquiv.apply_symm_apply, clsTE_apply, Hom.clsT_clsTInv]

/-- **`ρ : H_n(QE ⊗ QF; A) ≃+ π_n([QHA] ⊗ ([QE] ⊗ [QF]))`.** -/
def rhoE (n : ℤ) (E F : SymmetricSpectrum) :
    H A n (Hom.EF E F) ≃+ piH n (ob (Hom.Kq (HA A)) ⊗ (ob (Hom.Kq E) ⊗ ob (Hom.Kq F))) :=
  (Hom.wq (HA A) n E F).trans (clsTE A n E F).symm

theorem rhoE_apply (n : ℤ) {E F : SymmetricSpectrum} (z : H A n (Hom.EF E F)) :
    rhoE A n E F z = Hom.clsTInv (HA A) n E F (Hom.wq (HA A) n E F z) := by
  unfold rhoE
  rw [AddEquiv.trans_apply, clsTE_symm]

/-- **`ρ(x × y) = ΨH_*(hat x × hat y)`.** -/
theorem rhoE_hprod (i j n : ℤ) (h : i + j = n) {E F : SymmetricSpectrum} (x : H A i E) (y : H A j F) :
    rhoE A n E F (Hom.hprod (HA A) i j n h x y) =
      pmap n (ΨH (Hom.mH (HA A)) (ob (Hom.Kq E)) (ob (Hom.Kq F)))
        (ext i j n h (Hom.hat (HA A) i x) (Hom.hat (HA A) j y)) := by
  unfold rhoE
  rw [AddEquiv.trans_apply, AddEquiv.symm_apply_eq, clsTE_apply, Hom.hprod_eq]

theorem hatE_apply (i : ℤ) {E : SymmetricSpectrum} (x : H A i E) : hatE (HA A) i E x = Hom.hat (HA A) i x := rfl

end Rho

section HMaps

variable (p : ℕ) [Fact p.Prime]

local notation "k" => ZMod p

/-- The additive map of `H_i(−; k)` induced by an `H`-morphism `φ : [QX] ⟶ [QY]`. -/
def hHAdd (i : ℤ) {X Y : SymmetricSpectrum} (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y)) : H k i X →+ H k i Y :=
  (hatE (HA k) i Y).symm.toAddMonoidHom.comp
    ((pmap i (ob (Hom.Kq (HA k)) ◁ φ)).comp (hatE (HA k) i X).toAddMonoidHom)

/-- **The `k`-linear map of `H_i(−; k)` induced by an `H`-morphism.** -/
def hH (i : ℤ) {X Y : SymmetricSpectrum} (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y)) : H k i X →ₗ[k] H k i Y :=
  (hHAdd p i φ).toZModLinearMap p

theorem hat_hH (i : ℤ) {X Y : SymmetricSpectrum} (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y)) (x : H k i X) :
    Hom.hat (HA k) i (hH p i φ x) = pmap i (ob (Hom.Kq (HA k)) ◁ φ) (Hom.hat (HA k) i x) := by
  change hatE (HA k) i Y ((hatE (HA k) i Y).symm _) = _
  rw [AddEquiv.apply_symm_apply]
  rfl

theorem hH_ext (i : ℤ) {X Y : SymmetricSpectrum} (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y)) (x : H k i X) (z : H k i Y)
    (hz : Hom.hat (HA k) i z = pmap i (ob (Hom.Kq (HA k)) ◁ φ) (Hom.hat (HA k) i x)) : hH p i φ x = z := by
  apply (Hom.hat_bijective (HA k) i Y).1
  rw [hat_hH, hz]

theorem hH_comp (i : ℤ) {X Y Z : SymmetricSpectrum} (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y))
    (ψ : ob (Hom.Kq Y) ⟶ ob (Hom.Kq Z)) (x : H k i X) : hH p i (φ ≫ ψ) x = hH p i ψ (hH p i φ x) := by
  refine (hH_ext p i _ _ _ ?_).symm
  rw [hat_hH, hat_hH, ← pmap_comp, MonoidalCategory.whiskerLeft_comp]

theorem hH_id (i : ℤ) (X : SymmetricSpectrum) (x : H k i X) : hH p i (𝟙 (ob (Hom.Kq X))) x = x := by
  refine hH_ext p i _ _ _ ?_
  rw [MonoidalCategory.whiskerLeft_id, pmap_id]

theorem hH_qmap (i : ℤ) {X Y : SymmetricSpectrum} (f : X ⟶ Y) (x : H k i X) :
    hH p i (cofibrantToMonoidalHo.map (Hom.qmap f)) x = hmapA k i f x := by
  refine hH_ext p i _ _ _ ?_
  exact Hom.hat_natural (HA k) i f x

/-- The additive map of `H_n(Q− ⊗ QF; k)` induced by an `H`-morphism in the first variable. -/
def hEFAdd (n : ℤ) {X Y : SymmetricSpectrum} (F : SymmetricSpectrum) (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y)) :
    H k n (Hom.EF X F) →+ H k n (Hom.EF Y F) :=
  (rhoE k n Y F).symm.toAddMonoidHom.comp
    ((pmap n (ob (Hom.Kq (HA k)) ◁ (φ ▷ ob (Hom.Kq F)))).comp (rhoE k n X F).toAddMonoidHom)

/-- **The `k`-linear map of `H_n(Q− ⊗ QF; k)` induced by an `H`-morphism.** -/
def hEF (n : ℤ) {X Y : SymmetricSpectrum} (F : SymmetricSpectrum) (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y)) :
    H k n (Hom.EF X F) →ₗ[k] H k n (Hom.EF Y F) :=
  (hEFAdd p n F φ).toZModLinearMap p

theorem rho_hEF (n : ℤ) {X Y : SymmetricSpectrum} (F : SymmetricSpectrum) (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y))
    (z : H k n (Hom.EF X F)) :
    rhoE k n Y F (hEF p n F φ z) = pmap n (ob (Hom.Kq (HA k)) ◁ (φ ▷ ob (Hom.Kq F))) (rhoE k n X F z) := by
  change rhoE k n Y F ((rhoE k n Y F).symm _) = _
  rw [AddEquiv.apply_symm_apply]
  rfl

theorem hEF_ext (n : ℤ) {X Y : SymmetricSpectrum} (F : SymmetricSpectrum) (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y))
    (z : H k n (Hom.EF X F)) (w : H k n (Hom.EF Y F))
    (hw : rhoE k n Y F w = pmap n (ob (Hom.Kq (HA k)) ◁ (φ ▷ ob (Hom.Kq F))) (rhoE k n X F z)) :
    hEF p n F φ z = w := by
  apply (rhoE k n Y F).injective
  rw [rho_hEF, hw]

theorem hEF_comp (n : ℤ) {X Y Z : SymmetricSpectrum} (F : SymmetricSpectrum) (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y))
    (ψ : ob (Hom.Kq Y) ⟶ ob (Hom.Kq Z)) (z : H k n (Hom.EF X F)) :
    hEF p n F (φ ≫ ψ) z = hEF p n F ψ (hEF p n F φ z) := by
  refine (hEF_ext p n F _ _ _ ?_).symm
  rw [rho_hEF, rho_hEF, ← pmap_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]

theorem hEF_id (n : ℤ) (X F : SymmetricSpectrum) (z : H k n (Hom.EF X F)) :
    hEF p n F (𝟙 (ob (Hom.Kq X))) z = z := by
  refine hEF_ext p n F _ _ _ ?_
  rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, pmap_id]

/-- The summandwise map `⨁ⱼ H_{n-j}(φ) ⊗ 1` of an `H`-morphism. -/
def tmapH (n : ℤ) {X Y : SymmetricSpectrum} (F : SymmetricSpectrum) (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y)) :
    (DirectSum ℤ fun j => H k (n - j) X ⊗[k] H k j F) →ₗ[k] DirectSum ℤ fun j => H k (n - j) Y ⊗[k] H k j F :=
  DirectSum.lmap fun j => LinearMap.rTensor (H k j F) (hH p (n - j) φ)

set_option maxHeartbeats 1600000 in
/-- The product with an `H`-morphism in the first variable. -/
theorem hEF_hprod (i j n : ℤ) (h : i + j = n) {X Y : SymmetricSpectrum} (F : SymmetricSpectrum)
    (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y)) (x : H k i X) (y : H k j F) :
    hEF p n F φ (Hom.hprod (HA k) i j n h x y) = Hom.hprod (HA k) i j n h (hH p i φ x) y := by
  apply (rhoE k n Y F).injective
  rw [rho_hEF, rhoE_hprod, rhoE_hprod, hat_hH, ext_left_map, ← pmap_comp, ← pmap_comp, ΨH_natural_left]

/-- **Naturality of the Künneth map for all `H`-morphisms in the first variable.** -/
theorem kunJ_hH_natural (n : ℤ) {X Y : SymmetricSpectrum} (F : SymmetricSpectrum)
    (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y)) (t : DirectSum ℤ fun j => H k (n - j) X ⊗[k] H k j F) :
    kunJ k n Y F (tmapH p n F φ t) = hEF p n F φ (kunJ k n X F t) := by
  have e : (kunJ k n Y F).comp (tmapH p n F φ) = (hEF p n F φ).comp (kunJ k n X F) := by
    refine DirectSum.linearMap_ext k fun j => TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, tmapH, DirectSum.lmap_lof, LinearMap.rTensor_tmul]
    rw [kunJ_lof, kunJ_lof, hEF_hprod]
  exact LinearMap.congr_fun e t

theorem tmapH_comp (n : ℤ) {X Y Z : SymmetricSpectrum} (F : SymmetricSpectrum) (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y))
    (ψ : ob (Hom.Kq Y) ⟶ ob (Hom.Kq Z)) (t : DirectSum ℤ fun j => H k (n - j) X ⊗[k] H k j F) :
    tmapH p n F (φ ≫ ψ) t = tmapH p n F ψ (tmapH p n F φ t) := by
  have e : tmapH p n F (φ ≫ ψ) = (tmapH p n F ψ).comp (tmapH p n F φ) := by
    refine DirectSum.linearMap_ext k fun j => TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, tmapH, DirectSum.lmap_lof, LinearMap.rTensor_tmul]
    rw [hH_comp]
  exact LinearMap.congr_fun e t

theorem tmapH_id (n : ℤ) (X F : SymmetricSpectrum) (t : DirectSum ℤ fun j => H k (n - j) X ⊗[k] H k j F) :
    tmapH p n F (𝟙 (ob (Hom.Kq X))) t = t := by
  have e : tmapH p n F (𝟙 (ob (Hom.Kq X))) = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun j => TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, tmapH, DirectSum.lmap_lof, LinearMap.rTensor_tmul, LinearMap.id_apply]
    rw [hH_id]
  exact LinearMap.congr_fun e t

/-- **Bijectivity of the Künneth map passes to retracts in `H`.** -/
theorem kunJ_bijective_of_retract (n : ℤ) {X E : SymmetricSpectrum} (F : SymmetricSpectrum)
    (i : ob (Hom.Kq X) ⟶ ob (Hom.Kq E)) (r : ob (Hom.Kq E) ⟶ ob (Hom.Kq X)) (hir : i ≫ r = 𝟙 _)
    (hE : Function.Bijective (kunJ k n E F)) : Function.Bijective (kunJ k n X F) := by
  refine ⟨fun a b hab => ?_, fun z => ?_⟩
  · have h1 : kunJ k n E F (tmapH p n F i a) = kunJ k n E F (tmapH p n F i b) := by
      rw [kunJ_hH_natural, kunJ_hH_natural, hab]
    have h2 := congrArg (tmapH p n F r) (hE.1 h1)
    rwa [← tmapH_comp, ← tmapH_comp, hir, tmapH_id, tmapH_id] at h2
  · obtain ⟨w, hw⟩ := hE.2 (hEF p n F i z)
    refine ⟨tmapH p n F r w, ?_⟩
    rw [kunJ_hH_natural, hw, ← hEF_comp, hir, hEF_id]

/-- **Bijectivity of the Künneth map is invariant under isomorphisms in `H`.** -/
theorem kunJ_bijective_iff_of_iso (n : ℤ) {X E : SymmetricSpectrum} (F : SymmetricSpectrum)
    (e : ob (Hom.Kq X) ≅ ob (Hom.Kq E)) :
    Function.Bijective (kunJ k n X F) ↔ Function.Bijective (kunJ k n E F) :=
  ⟨kunJ_bijective_of_retract p n F e.inv e.hom e.inv_hom_id,
    kunJ_bijective_of_retract p n F e.hom e.inv e.hom_inv_id⟩

end HMaps

/-! ### Boundaries -/

section Bdry

variable (p : ℕ) [Fact p.Prime]

local notation "k" => ZMod p

/-- The boundary `bdryM` as an additive map. -/
def bdryAdd (b : ℤ) (M : Ho.H) {Z X : Ho.H} (δ : Z ⟶ hoD.L ⊗ X) : piH (b + 1) (M ⊗ Z) →+ piH b (M ⊗ X) :=
  (σE b (M ⊗ X)).symm.toAddMonoidHom.comp (pmap (b + 1) (M ◁ δ ≫ eM M hoD.L X))

theorem bdryAdd_apply (b : ℤ) (M : Ho.H) {Z X : Ho.H} (δ : Z ⟶ hoD.L ⊗ X) (z : piH (b + 1) (M ⊗ Z)) :
    bdryAdd b M δ z = bdryM b M δ z := by
  change (σE b (M ⊗ X)).symm _ = σinv b (M ⊗ X) _
  rw [σinv_eq]

/-- The `ρ`-transported boundary `H_{b+1}(QE' ⊗ QF) → H_b(QE ⊗ QF)` of `δ ▷ N ≫ α`. -/
def Dbdry (b : ℤ) {E' E : SymmetricSpectrum} (F : SymmetricSpectrum) (δ : ob (Hom.Kq E') ⟶ hoD.L ⊗ ob (Hom.Kq E)) :
    H k (b + 1) (Hom.EF E' F) →+ H k b (Hom.EF E F) :=
  (rhoE k b E F).symm.toAddMonoidHom.comp ((bdryAdd b (ob (Hom.Kq (HA k)))
    (δ ▷ ob (Hom.Kq F) ≫ (α_ hoD.L (ob (Hom.Kq E)) (ob (Hom.Kq F))).hom)).comp (rhoE k (b + 1) E' F).toAddMonoidHom)

theorem rho_Dbdry (b : ℤ) {E' E : SymmetricSpectrum} (F : SymmetricSpectrum)
    (δ : ob (Hom.Kq E') ⟶ hoD.L ⊗ ob (Hom.Kq E)) (z : H k (b + 1) (Hom.EF E' F)) :
    rhoE k b E F (Dbdry p b F δ z) = bdryM b (ob (Hom.Kq (HA k)))
      (δ ▷ ob (Hom.Kq F) ≫ (α_ hoD.L (ob (Hom.Kq E)) (ob (Hom.Kq F))).hom) (rhoE k (b + 1) E' F z) := by
  show rhoE k b E F ((rhoE k b E F).symm (bdryAdd b (ob (Hom.Kq (HA k)))
    (δ ▷ ob (Hom.Kq F) ≫ (α_ hoD.L (ob (Hom.Kq E)) (ob (Hom.Kq F))).hom) (rhoE k (b + 1) E' F z))) = _
  rw [AddEquiv.apply_symm_apply]
  exact bdryAdd_apply _ _ _ _

/-- The `k`-linear homology boundary `H_a(E') → H_b(E)` of `δ`, for `a = b + 1`. -/
def hbdryL {a b : ℤ} (h : a = b + 1) {E' E : SymmetricSpectrum} (δ : ob (Hom.Kq E') ⟶ hoD.L ⊗ ob (Hom.Kq E)) :
    H k a E' →ₗ[k] H k b E :=
  ((hbdryAdd (HA k) b δ).toZModLinearMap p).comp (castH k h E').toLinearMap

theorem hbdryL_apply {a b : ℤ} (h : a = b + 1) {E' E : SymmetricSpectrum}
    (δ : ob (Hom.Kq E') ⟶ hoD.L ⊗ ob (Hom.Kq E)) (x : H k a E') :
    hbdryL p h δ x = Hom.hbdry (HA k) b δ (castH k h E' x) := hbdryAdd_apply (HA k) b δ _

/-- The summandwise boundary `⨁ⱼ ∂ ⊗ 1 : ⨁ⱼ H_{b+1-j}(E') ⊗ H_j F → ⨁ⱼ H_{b-j}(E) ⊗ H_j F`. -/
def tbdry (b : ℤ) {E' E : SymmetricSpectrum} (F : SymmetricSpectrum) (δ : ob (Hom.Kq E') ⟶ hoD.L ⊗ ob (Hom.Kq E)) :
    (DirectSum ℤ fun j => H k (b + 1 - j) E' ⊗[k] H k j F) →ₗ[k] DirectSum ℤ fun j => H k (b - j) E ⊗[k] H k j F :=
  DirectSum.lmap fun j => LinearMap.rTensor (H k j F) (hbdryL p (by omega : b + 1 - j = b - j + 1) δ)

omit [Fact p.Prime] in
/-- The boundary formula of `hprod_bdry`, at an arbitrary target degree. -/
theorem hprod_bdry' (i j b : ℤ) (hb : i + j = b) {E' E F : SymmetricSpectrum}
    (δ : ob (Hom.Kq E') ⟶ hoD.L ⊗ ob (Hom.Kq E)) (x : H k (i + 1) E') (y : H k j F) :
    rhoE k b E F (Hom.hprod (HA k) i j b hb (Hom.hbdry (HA k) i δ x) y) =
      bdryM b (ob (Hom.Kq (HA k))) (δ ▷ ob (Hom.Kq F) ≫ (α_ hoD.L (ob (Hom.Kq E)) (ob (Hom.Kq F))).hom)
        (rhoE k (b + 1) E' F (Hom.hprod (HA k) (i + 1) j (b + 1) (by omega) x y)) := by
  subst hb
  rw [rhoE_apply, rhoE_apply, Hom.hprod_bdry]
  exact Hom.clsTInv_clsT (HA k) _ _

/-- **The boundary square of the Künneth map**, for an arbitrary boundary `δ` in `H`. -/
theorem kunJ_bdry_square (b : ℤ) {E' E : SymmetricSpectrum} (F : SymmetricSpectrum)
    (δ : ob (Hom.Kq E') ⟶ hoD.L ⊗ ob (Hom.Kq E)) (t : DirectSum ℤ fun j => H k (b + 1 - j) E' ⊗[k] H k j F) :
    kunJ k b E F (tbdry p b F δ t) = Dbdry p b F δ (kunJ k (b + 1) E' F t) := by
  let D : H k (b + 1) (Hom.EF E' F) →ₗ[k] H k b (Hom.EF E F) := (Dbdry p b F δ).toZModLinearMap p
  have e : (kunJ k b E F).comp (tbdry p b F δ) = D.comp (kunJ k (b + 1) E' F) := by
    refine DirectSum.linearMap_ext k fun j => TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, tbdry, DirectSum.lmap_lof, LinearMap.rTensor_tmul]
    rw [kunJ_lof, kunJ_lof, hbdryL_apply]
    apply (rhoE k b E F).injective
    change _ = rhoE k b E F (Dbdry p b F δ _)
    rw [rho_Dbdry, hprod_bdry' p (b - j) j b (by omega) δ, hprod_castL]
  exact LinearMap.congr_fun e t

/-! ### Isomorphism boundaries -/

/-- `eM` as an isomorphism. -/
def eMIso (M L X : Ho.H) : M ⊗ (L ⊗ X) ≅ L ⊗ (M ⊗ X) :=
  (α_ M L X).symm ≪≫ whiskerRightIso (β_ M L) X ≪≫ α_ L M X

theorem bdryM_bijective_of_iso (b : ℤ) (M : Ho.H) {Z X : Ho.H} (δ : Z ≅ hoD.L ⊗ X) :
    Function.Bijective (bdryM b M δ.hom) := by
  have e : (bdryM b M δ.hom : piH (b + 1) (M ⊗ Z) → piH b (M ⊗ X)) =
      (σE b (M ⊗ X)).symm ∘ pmap (b + 1) (whiskerLeftIso M δ ≪≫ eMIso M hoD.L X).hom := by
    funext z
    rw [← bdryAdd_apply]
    rfl
  rw [e]
  exact (σE b (M ⊗ X)).symm.bijective.comp (pmap_iso_bijective _ _)

theorem hbdry_bijective_of_iso (b : ℤ) {E' E : SymmetricSpectrum} (δ : ob (Hom.Kq E') ≅ hoD.L ⊗ ob (Hom.Kq E)) :
    Function.Bijective (Hom.hbdry (HA k) b δ.hom) := by
  have e : (Hom.hbdry (HA k) b δ.hom : H k (b + 1) E' → H k b E) =
      (hatE (HA k) b E).symm ∘ bdryM b (ob (Hom.Kq (HA k))) δ.hom ∘ hatE (HA k) (b + 1) E' := by
    funext x
    simp only [Function.comp_apply]
    rw [← hatInv_eq]
    rfl
  rw [e]
  exact (hatE (HA k) b E).symm.bijective.comp
    ((bdryM_bijective_of_iso b _ δ).comp (hatE (HA k) (b + 1) E').bijective)

theorem tbdry_bijective_of_iso (b : ℤ) {E' E : SymmetricSpectrum} (F : SymmetricSpectrum)
    (δ : ob (Hom.Kq E') ≅ hoD.L ⊗ ob (Hom.Kq E)) : Function.Bijective (tbdry p b F δ.hom) := by
  have hc : ∀ j, Function.Bijective (LinearMap.rTensor (H k j F)
      (hbdryL p (by omega : b + 1 - j = b - j + 1) δ.hom)) := by
    intro j
    have hb : Function.Bijective (hbdryL p (by omega : b + 1 - j = b - j + 1) δ.hom) := by
      have : (hbdryL p (by omega : b + 1 - j = b - j + 1) δ.hom : _ → _) =
          Hom.hbdry (HA k) (b - j) δ.hom ∘ castH k (by omega : b + 1 - j = b - j + 1) E' := by
        funext x; exact hbdryL_apply p _ _ x
      rw [this]
      exact (hbdry_bijective_of_iso p (b - j) δ).comp (castH k _ E').bijective
    exact (LinearEquiv.rTensor (H k j F) (LinearEquiv.ofBijective _ hb)).bijective
  exact ⟨(DirectSum.lmap_injective _).2 fun j => (hc j).1, (DirectSum.lmap_surjective _).2 fun j => (hc j).2⟩

theorem Dbdry_bijective_of_iso (b : ℤ) {E' E : SymmetricSpectrum} (F : SymmetricSpectrum)
    (δ : ob (Hom.Kq E') ≅ hoD.L ⊗ ob (Hom.Kq E)) : Function.Bijective (Dbdry p b F δ.hom) := by
  have e : (Dbdry p b F δ.hom : _ → _) = (rhoE k b E F).symm ∘ bdryM b (ob (Hom.Kq (HA k)))
      (whiskerRightIso δ (ob (Hom.Kq F)) ≪≫ α_ hoD.L (ob (Hom.Kq E)) (ob (Hom.Kq F))).hom ∘ rhoE k (b + 1) E' F := by
    funext z
    apply (rhoE k b E F).injective
    simp only [Function.comp_apply, AddEquiv.apply_symm_apply]
    rw [rho_Dbdry]
    rfl
  rw [e]
  exact (rhoE k b E F).symm.bijective.comp ((bdryM_bijective_of_iso b _ _).comp (rhoE k (b + 1) E' F).bijective)

/-- **Along an isomorphism boundary `δ : [QE'] ≅ L ⊗ [QE]`, bijectivity of the Künneth map in degree `b + 1` for
`E'` is bijectivity in degree `b` for `E`.** -/
theorem kunJ_bijective_iff_of_bdry_iso (b : ℤ) {E' E : SymmetricSpectrum} (F : SymmetricSpectrum)
    (δ : ob (Hom.Kq E') ≅ hoD.L ⊗ ob (Hom.Kq E)) :
    Function.Bijective (kunJ k (b + 1) E' F) ↔ Function.Bijective (kunJ k b E F) :=
  bij_iff_of_square _ _ _ _ (tbdry_bijective_of_iso p b F δ) (Dbdry_bijective_of_iso p b F δ)
    (fun t => kunJ_bdry_square p b F δ.hom t)

/-- **The Künneth map for `E` and for its suspension `susp E`.** -/
theorem kunJ_bijective_iff_susp (F E : SymmetricSpectrum) :
    (∀ n, Function.Bijective (kunJ k n (Hom.susp E) F)) ↔ ∀ n, Function.Bijective (kunJ k n E F) := by
  constructor
  · intro h b
    exact (kunJ_bijective_iff_of_bdry_iso p b F (Hom.suspIso E)).1 (h (b + 1))
  · intro h n
    obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
    exact (kunJ_bijective_iff_of_bdry_iso p b F (Hom.suspIso E)).2 (h b)

end Bdry

end StableAdams.ConnectiveComplexKTheory.FieldKun
