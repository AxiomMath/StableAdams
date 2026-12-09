module

public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.HomologyBoundary
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Circle.IsPushout
public import StableAdams.CategoryTheory.Monoidal.IntervalObject.Suspension
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.Cofibrant
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual cofiber boundary

Inputs: the internal cocones (`StableAdams.IntervalObjectMappingCone`: `attachedCone`, `suspension`,
`attachedCollapse`, `attached_cof`, `cylinder_cof`) and the pointed circle pushout
(`StableAdams.PointedCircleIntervalQuotient.pointedCircle_isPushout`).

* **`suspTensorIso A : suspension A ≅ A ⊗ F₀(S¹)`** (point-set), carrying the suspension path to `A ◁ F₀(q)`;
* `suspH A : [suspension A] ≅ L ⊗ [A]` in `H` (`L = [F₀(S¹ ∧ S⁰)]`, the sphere family), through the braiding
  to the left suspension;
* **`cofBdry f : [C(f)] ⟶ L ⊗ [A]`**, the actual Puppe boundary `attachedCollapse` of the mapping cone;
* for `f : E ⟶ E'`, the derived cofiber `C(Qf)` and **`hcofBdry`** `H_{i+1}(C(Qf); K) → H_i(E; K)`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.IntervalObjectMappingCone StableAdams.PointedCircleIntervalQuotient
open scoped ZeroObject

variable (A : SymmetricSpectrum)

/-- `T ↦ A ⊗ F₀ T`. -/
abbrev G : PointedSSet.{0} ⥤ SymmetricSpectrum := freeSpectrum 0 ⋙ tensorLeft A

instance freePres : PreservesColimitsOfSize.{0, 0} (freeSpectrum 0) := (freeSpectrumAdj 0).leftAdjoint_preservesColimits

instance tensorPres : PreservesColimitsOfSize.{0, 0} (tensorLeft A) := (ihom.adjunction A).leftAdjoint_preservesColimits

theorem G_pushout : IsPushout ((G A).map pointedIntervalPair) ((G A).map (pointedToZero _))
    ((G A).map intervalCircleQuotient) ((G A).map (pointedFromZero PointedSSet.circle)) :=
  pointedCircle_isPushout.map (G A)

/-- `A ⊗ F₀ S⁰ ≅ A`. -/
def unitG : (G A).obj (𝟙_ _) ≅ A :=
  whiskerLeftIso A (Functor.Monoidal.εIso (freeSpectrum 0)).symm ≪≫ ρ_ A

theorem endpt_G (i : Fin 2) : (G A).map (endpt i) = (unitG A).hom ≫ tensorPoint (intervalEnd i) A := by
  simp [unitG, tensorPoint, intervalEnd]

/-- `A ⊗ F₀(S⁰ ∨ S⁰) ≅ A ⨿ A`. -/
def cpG : (G A).obj ((𝟙_ PointedSSet.{0}) ⨿ (𝟙_ PointedSSet.{0})) ≅ A ⨿ A :=
  (PreservesColimitPair.iso (G A) _ _).symm ≪≫ coprod.mapIso (unitG A) (unitG A)

theorem comp_pair (i : Fin 2) (c : (𝟙_ PointedSSet.{0}) ⟶ (𝟙_ PointedSSet.{0}) ⨿ (𝟙_ PointedSSet.{0}))
    (hc : c ≫ pointedIntervalPair = endpt i) :
    (G A).map c ≫ (G A).map pointedIntervalPair = (G A).map (endpt i) := by
  rw [← Functor.map_comp, hc]

theorem cpG_pair : (G A).map pointedIntervalPair ≫ 𝟙 _ =
    (cpG A).hom ≫ endpointPair intervalSpectrum (intervalEnd 0) (intervalEnd 1) A := by
  rw [Category.comp_id, ← Iso.inv_comp_eq]
  apply coprod.hom_ext
  · simp only [cpG, Iso.trans_inv, Iso.symm_inv, coprod.mapIso_inv, PreservesColimitPair.iso_hom, Category.assoc,
      coprod.inl_map_assoc, coprodComparison, coprod.inl_desc_assoc,
      comp_pair A 0 coprod.inl (by simp [pointedIntervalPair]), endpt_G, Iso.inv_hom_id_assoc, endpointPair,
      coprod.inl_desc]
  · simp only [cpG, Iso.trans_inv, Iso.symm_inv, coprod.mapIso_inv, PreservesColimitPair.iso_hom, Category.assoc,
      coprod.inr_map_assoc, coprodComparison, coprod.inr_desc_assoc,
      comp_pair A 1 coprod.inr (by simp [pointedIntervalPair]), endpt_G, Iso.inv_hom_id_assoc, endpointPair,
      coprod.inr_desc]

theorem G_zero : IsZero ((G A).obj pointedZero) :=
  (isZero_zero SymmetricSpectrum).of_iso
    ((pointedZero_isZero.isInitial.isInitialObj (G A)).uniqueUpToIso (isZero_zero _).isInitial)

/-- The suspension square transported from the pointed circle pushout. -/
theorem susp_pushout : IsPushout (coprod.desc (0 : A ⟶ (0 : SymmetricSpectrum)) 0)
    (endpointPair intervalSpectrum (intervalEnd 0) (intervalEnd 1) A)
    ((G_zero A).isoZero.inv ≫ (G A).map (pointedFromZero PointedSSet.circle)) ((G A).map intervalCircleQuotient) :=
  (G_pushout A).flip.of_iso (cpG A) (G_zero A).isoZero (Iso.refl _) (Iso.refl _)
    ((isZero_zero _).eq_of_tgt _ _) (cpG_pair A) (by simp) (by simp)

/-- **The suspension is `A ⊗ F₀(S¹)`.** -/
def suspTensorIso : suspension intervalSpectrum (intervalEnd 0) (intervalEnd 1) A ≅ A ⊗ (freeSpectrum 0).obj PointedSSet.circle :=
  (IsPushout.of_hasPushout (coprod.desc (0 : A ⟶ (0 : SymmetricSpectrum)) 0)
    (endpointPair intervalSpectrum (intervalEnd 0) (intervalEnd 1) A)).isoIsPushout _ _ (susp_pushout A)

theorem suspTensorIso_path :
    suspensionPath intervalSpectrum (intervalEnd 0) (intervalEnd 1) A ≫ (suspTensorIso A).hom =
      A ◁ (freeSpectrum 0).map intervalCircleQuotient :=
  IsPushout.inr_isoIsPushout_hom _ _ _ _

/-! ### The boundary in `H` -/

/-- The suspension of a cofibrant spectrum, as a cofibrant spectrum. -/
def SA (A : CofSp) : CofSp :=
  ⟨suspension intervalSpectrum (intervalEnd 0) (intervalEnd 1) A.obj, cylinder_cof _ _ A.property zero_cof⟩

/-- The point-set identification `suspension A ≅ A ⊗ F₀(S¹ ∧ S⁰)`. -/
def suspSphIso (A : CofSp) : (SA A).obj ≅ (A ⊗ Fc 0 (sphK 1 (𝟙_ PointedSSet.{0}))).obj :=
  suspTensorIso A.obj ≪≫ whiskerLeftIso A.obj ((freeSpectrum 0).mapIso (ρ_ PointedSSet.circle).symm)

/-- **`[suspension A] ≅ L ⊗ [A]`** in `H` (left suspension). -/
def suspH (A : CofSp) : ob (SA A) ≅ hoD.L ⊗ ob A :=
  cofibrantToMonoidalHo.mapIso (cofIso (suspSphIso A)) ≪≫ (μI A (Fc 0 (sphK 1 (𝟙_ PointedSSet.{0})))).symm ≪≫
    β_ (ob A) hoD.L

/-- The mapping cone of a map of cofibrant spectra, as a cofibrant spectrum. -/
def cofC {A B : CofSp} (f : A.obj ⟶ B.obj) : CofSp :=
  ⟨attachedCone intervalSpectrum (intervalEnd 0) (intervalEnd 1) f, attached_cof f A.property B.property⟩

/-- **The actual cofiber boundary** `[C(f)] ⟶ L ⊗ [A]`: the Puppe collapse `attachedCollapse` followed by the
suspension identification. -/
def cofBdry {A B : CofSp} (f : A.obj ⟶ B.obj) : ob (cofC f) ⟶ hoD.L ⊗ ob A :=
  cofibrantToMonoidalHo.map (cofHom (X := cofC f) (Y := SA A)
    (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) f)) ≫ (suspH A).hom

/-! ### Homology -/

/-- The derived cofiber `C(Qf)` of `f : E ⟶ E'`. -/
abbrev qcof {E E' : SymmetricSpectrum} (f : E ⟶ E') : SymmetricSpectrum :=
  attachedCone intervalSpectrum (intervalEnd 0) (intervalEnd 1) (cofRep.map f)

/-- The boundary of the derived cofiber in `H`. -/
def δH {E E' : SymmetricSpectrum} (f : E ⟶ E') : ob (Hom.Kq (qcof f)) ⟶ hoD.L ⊗ ob (Hom.Kq E) :=
  (isoOfW (X := Hom.Kq (qcof f)) (Y := cofC (A := Hom.Kq E) (B := Hom.Kq E') (cofRep.map f))
    (cofRepπ.app _) (q_WOmega _)).hom ≫ cofBdry (A := Hom.Kq E) (B := Hom.Kq E') (cofRep.map f)

variable (K : SymmetricSpectrum) [MonObj K]

/-- **The homology cofiber boundary** `H_{i+1}(C(Qf); K) → H_i(E; K)`. -/
abbrev hcofBdry (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') (x : Hom.hom K (i + 1) (qcof f)) : Hom.hom K i E :=
  Hom.hbdry K i (δH f) x

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
