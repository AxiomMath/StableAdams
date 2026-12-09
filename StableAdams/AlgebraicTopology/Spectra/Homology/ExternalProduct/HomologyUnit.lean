module

public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.Homology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Left unitality of the homology external product

Generic over a
monoid `K` of symmetric spectra.

* `clsM β`: the strict degree-zero class of `β : 𝟙 ⟶ M`;
* **`extS_strict_left`**: the external product with a strict class on the left is the point-set map
  `λ⁻¹ ≫ β ▷ N`;
* `uIso : H_0(S; K) ≃+ Coef K` (along `K ◁ q_𝟙` and `ρ_K`), and the unit class `hunit = uIso⁻¹ 1`, `1` the
  class `unitClass K = [η]`;
* **`hprod_unit_left`**: `λ_*(1 × y) = y`, `λ : Q𝟙 ⊗ QF ⟶ QF` from `q_𝟙` and the left unitor.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

attribute [local instance] stableModelStructure

/-- The strict degree-zero class of a point-set map `𝟙 ⟶ M`. -/
def clsM {M : SymmetricSpectrum} (β : 𝟙_ SymmetricSpectrum ⟶ M) : ((trueGroups 0).obj M : Type) :=
  sphereHomEquivTrue0 M (LS.map β)

theorem clsM_map {M M' : SymmetricSpectrum} (β : 𝟙_ SymmetricSpectrum ⟶ M) (f : M ⟶ M') :
    (trueGroups 0).map f (clsM β) = clsM (β ≫ f) := by
  unfold clsM
  rw [Functor.map_comp]
  exact (sphereHomEquivTrue0_comp_map f (LS.map β)).symm

/-- A strict class in `H`. -/
theorem toHq_strict {M : SymmetricSpectrum} (β : 𝟙_ SymmetricSpectrum ⟶ M) (β' : 𝟙_ SymmetricSpectrum ⟶ cofRep.obj M)
    (hβ : β' ≫ cofRepπ.app M = β) : toHq 0 (clsM β) = repM 0 (ob (Kq M)) (strictH β') := by
  unfold toHq strictH
  rw [AddEquiv.symm_apply_eq, AddEquiv.symm_apply_eq, repM0_eq, Iso.inv_hom_id_assoc, facIso_inv_natural,
    Φ0_apply]
  have e1 := sphereHomEquivTrue0_comp (E := (G.obj (ob (Kq M))).as.obj) (E' := cofRep.obj M)
    (LS.map β' ≫ (facIso (Kq M)).inv) (facIso (Kq M)).hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at e1
  refine Eq.trans ?_ (congrArg (cq 0 M) e1)
  change clsM β = ((trueGroups 0).map (cofRepπ.app M)) (clsM β')
  rw [clsM_map, hβ]

set_option backward.isDefEq.respectTransparency true in
theorem hom_left {M N : SymmetricSpectrum} (β' : 𝟙_ SymmetricSpectrum ⟶ cofRep.obj M) :
    ((λ_ (Kq N)).inv ≫ cofHom (X := 𝟙_ CofSp) (Y := Kq M) β' ▷ Kq N).hom =
      (λ_ (cofRep.obj N)).inv ≫ β' ▷ cofRep.obj N := by
  have h3 : (cofHom (X := 𝟙_ CofSp) (Y := Kq M) β').hom = β' :=
    (ObjectProperty.fullyFaithfulι IsCof).map_preimage (X := 𝟙_ CofSp) (Y := Kq M) β'
  simp [h3]

set_option maxHeartbeats 1600000 in
/-- **The external product with a strict class on the left.** -/
theorem extS_strict_left (j : ℤ) {M N : SymmetricSpectrum} (β : 𝟙_ SymmetricSpectrum ⟶ M)
    (y : ((trueGroups j).obj N : Type)) :
    extS 0 j j (by omega) (clsM β) y = (trueGroups j).map ((λ_ N).inv ≫ β ▷ N) y := by
  obtain ⟨β', hβ⟩ := liftQ M β
  unfold extS
  rw [toHq_strict β β' hβ, repM_strict, ext_strict, Φ0_natural]
  unfold toHq
  rw [AddEquiv.apply_symm_apply, hom_left]
  refine (tg_sq j _ _ (cofRepπ.app N) ((λ_ N).inv ≫ β ▷ N) ?_ _).trans ?_
  · rw [MonoidalCategory.tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, hβ, ← whisker_exchange,
      ← leftUnitor_inv_naturality_assoc]
    rfl
  · exact congrArg _ ((cq j N).apply_symm_apply y)

/-! ### The unit class -/

variable (K : SymmetricSpectrum) [MonObj K]

/-- `H_0(S; K) ≃+ Coef K` along `K ◁ q_𝟙` and the right unitor. -/
def uIso : hom K 0 (𝟙_ SymmetricSpectrum) ≃+ Coef K :=
  (AddEquiv.ofBijective ((trueGroups 0).map (K ◁ cofRepπ.app (𝟙_ SymmetricSpectrum))).hom
    (trueGroups_bij _ (whiskerLeft_WOmega_of_cof_arbitrary K (cofRep_cofibrant _) isCof_unit _ (q_WOmega _)) 0)).trans
  ((trueGroups 0).mapIso (ρ_ K)).addCommGroupIsoToAddEquiv

/-- **The unit class** `1 ∈ H_0(S; K)`, corresponding to the unit `unitClass K = [η]`. -/
def hunit : hom K 0 (𝟙_ SymmetricSpectrum) := (uIso K).symm 1

theorem uIso_hunit : uIso K (hunit K) = 1 := (uIso K).apply_symm_apply 1

/-- The left unitor `Q𝟙 ⊗ QF ⟶ QF`. -/
abbrev lamQ (X : SymmetricSpectrum) : cofRep.obj (𝟙_ SymmetricSpectrum) ⊗ X ⟶ X :=
  cofRepπ.app (𝟙_ SymmetricSpectrum) ▷ X ≫ (λ_ X).hom

/-- The right unitor `QE ⊗ Q𝟙 ⟶ QE`. -/
abbrev rhoQ (X : SymmetricSpectrum) : X ⊗ cofRep.obj (𝟙_ SymmetricSpectrum) ⟶ X :=
  X ◁ cofRepπ.app (𝟙_ SymmetricSpectrum) ≫ (ρ_ X).hom

omit [MonObj K] in
theorem unit_strict_aux (g0 : 𝟙_ SymmetricSpectrum ⟶ cofRep.obj (𝟙_ SymmetricSpectrum))
    (hg0 : g0 ≫ cofRepπ.app _ = 𝟙 _) (e : 𝟙_ SymmetricSpectrum ⟶ K) :
    ((λ_ _).inv ≫ (e ⊗ₘ g0)) ≫ K ◁ cofRepπ.app _ = e ≫ (ρ_ K).inv := by
  rw [Category.assoc, ← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, hg0,
    tensorHom_id, unitors_inv_equal, ← rightUnitor_inv_naturality]

/-- The unit class is the strict class of `η ⊗ g0`. -/
theorem hunit_eq (g0 : 𝟙_ SymmetricSpectrum ⟶ cofRep.obj (𝟙_ SymmetricSpectrum))
    (hg0 : g0 ≫ cofRepπ.app _ = 𝟙 _) : hunit K = clsM ((λ_ _).inv ≫ (η[K] ⊗ₘ g0)) := by
  unfold hunit
  rw [AddEquiv.symm_apply_eq]
  change (1 : Coef K) = (trueGroups 0).map (ρ_ K).hom ((trueGroups 0).map (K ◁ cofRepπ.app _) (clsM _))
  rw [clsM_map, clsM_map, unit_strict_aux K g0 hg0, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

omit [MonObj K] in
theorem coh_left (X : SymmetricSpectrum) :
    (ρ_ K).inv ▷ (K ⊗ X) ≫ tensorμ K (𝟙_ _) K X ≫ (K ⊗ K) ◁ (λ_ X).hom = (α_ K K X).inv := by
  have hb : (β_ (𝟙_ SymmetricSpectrum) K).hom = (λ_ K).hom ≫ (ρ_ K).inv := by
    rw [← braiding_rightUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [tensorμ, hb]
  monoidal

theorem point_unit_left (X : SymmetricSpectrum) (g0 : 𝟙_ SymmetricSpectrum ⟶ cofRep.obj (𝟙_ SymmetricSpectrum))
    (hg0 : g0 ≫ cofRepπ.app _ = 𝟙 _) :
    ((λ_ (K ⊗ X)).inv ≫ ((λ_ _).inv ≫ (η[K] ⊗ₘ g0)) ▷ (K ⊗ X)) ≫ Ψ K _ X ≫ K ◁ lamQ X = 𝟙 _ := by
  have h1 := Ψ_natural K (cofRepπ.app (𝟙_ SymmetricSpectrum)) (𝟙 X)
  rw [MonoidalCategory.whiskerLeft_id, tensorHom_id, tensorHom_id] at h1
  rw [MonoidalCategory.whiskerLeft_comp, ← reassoc_of% h1, Category.assoc, ← comp_whiskerRight_assoc,
    unit_strict_aux K g0 hg0, comp_whiskerRight]
  unfold Ψ
  simp only [Category.assoc]
  rw [← whisker_exchange, reassoc_of% (coh_left K X), associator_inv_naturality_left_assoc,
    ← leftUnitor_inv_whiskerRight_assoc, ← comp_whiskerRight, ← comp_whiskerRight, MonObj.one_mul, Iso.inv_hom_id,
    id_whiskerRight]

/-- **Left unitality**: `λ_*(1 × y) = y`. -/
theorem hprod_unit_left (j : ℤ) {F : SymmetricSpectrum} (y : hom K j F) :
    (trueGroups j).map (K ◁ lamQ (cofRep.obj F)) (wq K j (𝟙_ SymmetricSpectrum) F
      (hprod K 0 j j (by omega) (hunit K) y)) = y := by
  obtain ⟨g0, hg0⟩ := liftQ (𝟙_ SymmetricSpectrum) (𝟙 _)
  rw [wq_apply, wq_hprod, hunit_eq K g0 hg0, extS_strict_left, tg_comp, tg_comp, point_unit_left K _ g0 hg0,
    CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom
