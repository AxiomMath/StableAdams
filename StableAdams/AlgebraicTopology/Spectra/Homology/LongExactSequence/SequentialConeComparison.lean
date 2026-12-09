module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Tensor.SymmetricSuspensionIso
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.MappingCone
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.EnrichedAdjunction.Vertex
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.BoundaryNaturality
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.PuppeExactAtTarget
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Circle.IntervalQuotientDesc
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.ProjectiveCornerMap
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `V` of the actual sequential cone, collapse and suspension against the internal symmetric ones

Inputs: the pointed tensor comparison of `V` (`StableAdams.SequentialSpectrumTensor.SequentialToSymmetricSmash.vTensorIso`,
`pVTensorEquiv`, `pKap_natural_right`, `vSuspensionIso`).

* **`pVTensorEquiv_natK`**, **`vTensorIso_natK`**: naturality of `V(X ∧ K) ≅ V X ⊗ F₀ K` in the pointed
  simplicial set `K`;
* `quotient_V`: `V` of the actual sequential cone quotient `cone A ⟶ suspension A` is `V A ◁ F₀(I → S¹)`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.ConeV

open StableAdams.GammaSpaceHomotopyTheory (Spectrum PtSSet ptCircle)
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.VEnr ProjLevel
open StableAdams.SequentialSpectrumTensor StableAdams.SequentialSpectrumTensor.SequentialToSymmetricSmash StableAdams.PointedCircleIntervalQuotient StableAdams.SectionedFibrationClassification.SymStab
open Simplicial Opposite StableAdams.IntervalObjectMappingCone
open scoped ZeroObject

/-- `pKapX` against a map of pointed simplicial sets, inverse form. -/
lemma pKapX_inv_natural_right (X : Spectrum.{0}) (n : ℕ) {K K' : PtSSet.{0}} (g : K ⟶ K') :
    (pKapX X n K).inv ≫ ((Lfree n).obj (X.E n) ◁ (freeSpectrum 0).map (PointedSSet.fromSimplicialPointed.map g)) =
      (Lfree n).map (PtSSet.smashMap (𝟙 _) g) ≫ (pKapX X n K').inv := by
  have h := pKap_natural_right n (X.E n) g
  dsimp only [pKapX, pointFree, pointP] at h ⊢
  exact (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 h).trans (Category.assoc _ _ _))

/-- The levelwise map `X ∧ K ⟶ X ∧ K'`. -/
def tensorMapK (X : Spectrum.{0}) {K K' : PtSSet.{0}} (g : K ⟶ K') : tensor X K ⟶ tensor X K' :=
  StableAdams.SequentialMappingCone.SequentialCone.externalMap (𝟙 X) g

lemma tensorMapK_f (X : Spectrum.{0}) {K K' : PtSSet.{0}} (g : K ⟶ K') (n : ℕ) :
    (tensorMapK X g).f n = PtSSet.smashMap (𝟙 _) g := rfl

/-- **Naturality of `pVTensorEquiv` in the pointed simplicial set.** -/
theorem pVTensorEquiv_natK (X : Spectrum.{0}) {K K' : PtSSet.{0}} (g : K ⟶ K') (Z : SymmetricSpectrum)
    (G : forgetSeqLeft.obj X ⊗ pointFree K' ⟶ Z) :
    pVTensorEquiv X K Z ((forgetSeqLeft.obj X ◁ (freeSpectrum 0).map (PointedSSet.fromSimplicialPointed.map g)) ≫ G) =
      tensorMapK X g ≫ pVTensorEquiv X K' Z G := by
  refine Spectrum.hom_ext fun n => ?_
  rw [spec_comp_f, pVTensorEquiv_f, pVTensorEquiv_f, tensorMapK_f]
  refine Eq.trans (congrArg _ ?_) ((adjN n).homEquiv_naturality_left (X' := (tensor X K).E n)
    (X := (tensor X K').E n) (PtSSet.smashMap (𝟙 (X.E n)) g) _)
  have h := pKapX_inv_natural_right X n g
  dsimp only [pointFree, pointP, pKapX] at h ⊢
  exact natK_abs _ _ _ _ _ h G

/-- **Naturality of `V(X ∧ K) ≅ V X ⊗ F₀ K` in `K`.** -/
theorem vTensorIso_natK (X : Spectrum.{0}) {K K' : PtSSet.{0}} (g : K ⟶ K') :
    forgetSeqLeft.map (tensorMapK X g) ≫ (vTensorIso K').hom.app X =
      (vTensorIso K).hom.app X ≫ forgetSeqLeft.obj X ◁ (freeSpectrum 0).map (PointedSSet.fromSimplicialPointed.map g) := by
  apply (forgetSeqAdj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, ← Category.comp_id ((vTensorIso K').hom.app X), vTensorIso_homEquiv,
    ← Category.comp_id (forgetSeqLeft.obj X ◁ _), vTensorIso_homEquiv, pVTensorEquiv_natK]
  rfl

/-! ### The pointed interval `(Δ[1], 1)` as the quotient `I₊ / {1}` -/

/-- The sequential pointed interval as a port pointed simplicial set. -/
abbrev P : PointedSSet.{0} := pointP StableAdams.SequentialMappingCone.SequentialCone.pointedInterval

/-- The identification of the underlying simplicial set with `Δ[1]`. -/
def ιP : (Δ[1] : SSet.{0}) ⟶ P.right := 𝟙 _

/-- The quotient `I₊ ⟶ (Δ[1], 1)`. -/
def ν : Iplus ⟶ P := Under.homMk (coprod.desc P.hom ιP) (coprod.inl_desc _ _)

lemma ν_inr : (coprod.inr : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1]) ≫ ν.right = ιP := coprod.inr_desc _ _

theorem ν_endpt_one : endpt 1 ≫ ν = pointedToZero _ ≫ pointedFromZero P := by
  apply unit_hom_ext
  rw [unitVal_endpt_comp]
  change ((coprod.inr : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1]) ≫ ν.right).app _ _ = _
  rw [ν_inr]
  rfl

/-- The descent along `ν`. -/
def νDesc {X : PointedSSet.{0}} (g : Iplus ⟶ X) (h₁ : endpt 1 ≫ g = pointedToZero _ ≫ pointedFromZero X) :
    P ⟶ X :=
  Under.homMk ((𝟙 _ : P.right ⟶ (Δ[1] : SSet.{0})) ≫ coprod.inr ≫ g.right)
    (interval_endpoint_restriction g 1 h₁)

theorem ν_desc {X : PointedSSet.{0}} (g : Iplus ⟶ X) (h₁ : endpt 1 ≫ g = pointedToZero _ ≫ pointedFromZero X) :
    ν ≫ νDesc g h₁ = g := by
  apply Under.UnderMorphism.ext
  apply coprod.hom_ext
  · change coprod.inl ≫ coprod.desc P.hom ιP ≫ _ = coprod.inl ≫ g.right
    rw [coprod.inl_desc_assoc]
    exact (Under.w (νDesc g h₁)).trans (Under.w g).symm
  · change coprod.inr ≫ coprod.desc P.hom ιP ≫ _ = coprod.inr ≫ g.right
    rw [coprod.inr_desc_assoc]
    rfl

theorem ν_hom_ext {X : PointedSSet.{0}} {f g : P ⟶ X} (h : ν ≫ f = ν ≫ g) : f = g := by
  apply Under.UnderMorphism.ext
  have e := congrArg (fun a => (coprod.inr : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1]) ≫ a.right) h
  simp only [Under.comp_right, ← Category.assoc, ν_inr] at e
  exact e

theorem ν_cocone_right (s : PushoutCocone (endpt 1) (pointedToZero (𝟙_ PointedSSet.{0}))) :
    endpt 1 ≫ s.inl = pointedToZero _ ≫ pointedFromZero s.pt := by
  rw [s.condition, pointedZero_isZero.eq_of_src s.inr (pointedFromZero s.pt)]

/-- **`(Δ[1], 1) = I₊ / {1}`.** -/
theorem ν_isPushout : IsPushout (endpt 1) (pointedToZero (𝟙_ PointedSSet.{0})) ν (pointedFromZero P) where
  w := ν_endpt_one
  isColimit' := ⟨PushoutCocone.IsColimit.mk _ (fun s => νDesc s.inl (ν_cocone_right s))
    (fun s => ν_desc _ _) (fun _ => pointedZero_isZero.eq_of_src _ _)
    (fun s _ hm _ => ν_hom_ext (hm.trans (ν_desc _ _).symm))⟩

/-- The vertex `0` of the sequential pointed interval. -/
def e0' : PtSSet.plus.obj (Δ[0] : SSet.{0}) ⟶ StableAdams.SequentialMappingCone.SequentialCone.pointedInterval :=
  PtSSet.plusLift (vI 0)

theorem ν_endpt_zero : endpt 0 ≫ ν = u0.hom ≫ PointedSSet.fromSimplicialPointed.map e0' := by
  apply unit_hom_ext
  rw [unitVal_endpt_comp]
  change ((coprod.inr : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1]) ≫ ν.right).app _ _ = _
  rw [ν_inr]
  rfl

/-- The sequential cone quotient `(Δ[1], 1) ⟶ S¹` against the circle quotient `intervalCircleQuotient`. -/
theorem ν_circle :
    ν ≫ PointedSSet.fromSimplicialPointed.map StableAdams.SequentialMappingCone.SequentialCone.intervalQuot ≫ circlePointIso.hom =
      intervalCircleQuotient := by
  apply Under.UnderMorphism.ext
  apply coprod.hom_ext
  · exact (Under.w (ν ≫ _ ≫ _)).trans (Under.w intervalCircleQuotient).symm
  · rw [intervalCircleQuotient_inr]
    simp only [Under.comp_right, ← Category.assoc, ν_inr]
    ext k x
    exact congrArg (fun f => f.app k x) StableAdams.SectionedFibrationClassification.SymSp.quot_circleIsoSSet_inv

/-! ### The internal symmetric cone is `X ⊗ F₀(Δ[1], 1)` -/

theorem cone_G_pushout (X : SymmetricSpectrum) :
    IsPushout (tensorPoint (StableAdams.IntervalObjectMappingCone.intervalEnd 1) X) (0 : X ⟶ (0 : SymmetricSpectrum))
      (X ◁ (freeSpectrum 0).map ν) (0 : (0 : SymmetricSpectrum) ⟶ X ⊗ (freeSpectrum 0).obj P) :=
  (ν_isPushout.map (CofBdry.G X)).of_iso (CofBdry.unitG X) (Iso.refl _) (CofBdry.G_zero X).isoZero (Iso.refl _)
    (by rw [CofBdry.endpt_G]; simp) ((isZero_zero _).eq_of_tgt _ _) (by simp) ((CofBdry.G_zero X).eq_of_src _ _)

/-- **`cone X ≅ X ⊗ F₀(Δ[1], 1)`.** -/
def θ (X : SymmetricSpectrum) :
    StableAdams.IntervalObjectMappingCone.cone StableAdams.IntervalObjectMappingCone.intervalSpectrum (StableAdams.IntervalObjectMappingCone.intervalEnd 1) X ≅
      X ⊗ pointFree StableAdams.SequentialMappingCone.SequentialCone.pointedInterval :=
  (IsPushout.of_hasPushout _ _).isoIsPushout _ _ (cone_G_pushout X)

@[reassoc] theorem conePath_θ (X : SymmetricSpectrum) :
    StableAdams.IntervalObjectMappingCone.conePath StableAdams.IntervalObjectMappingCone.intervalSpectrum (StableAdams.IntervalObjectMappingCone.intervalEnd 1) X ≫
      (θ X).hom = X ◁ (freeSpectrum 0).map ν :=
  IsPushout.inl_isoIsPushout_hom _ _ _ _

theorem coneBase_θ (X : SymmetricSpectrum) :
    StableAdams.IntervalObjectMappingCone.coneBase StableAdams.IntervalObjectMappingCone.intervalSpectrum (StableAdams.IntervalObjectMappingCone.intervalEnd 0)
        (StableAdams.IntervalObjectMappingCone.intervalEnd 1) X ≫ (θ X).hom =
      (ρ_ X).inv ≫ X ◁ e₀.hom ≫ X ◁ (freeSpectrum 0).map (PointedSSet.fromSimplicialPointed.map e0') := by
  rw [StableAdams.IntervalObjectMappingCone.coneBase, Category.assoc, conePath_θ, tensorPoint, StableAdams.IntervalObjectMappingCone.intervalEnd,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
  congr 2
  rw [Category.assoc, ← Functor.map_comp, ν_endpt_zero, Functor.map_comp, freeZero_ε]
  simp only [e₀, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]

/-! ### The image of the vertex inclusion -/

theorem inclusion_eq (A : Spectrum.{0}) :
    StableAdams.SequentialMappingCone.SequentialCone.inclusion A = tX A ≫ tensorMapK A e0' := by
  refine Spectrum.hom_ext fun n => ?_
  apply NatTrans.ext
  funext k
  apply Pointed.Hom.ext
  funext a
  rfl

theorem vT_unit (X : Spectrum.{0}) :
    forgetSeqLeft.map (tX X) ≫ (vTensorIso (PtSSet.plus.obj (Δ[0] : SSet.{0}))).hom.app X =
      (ρ_ (forgetSeqLeft.obj X)).inv ≫ forgetSeqLeft.obj X ◁ e₀.hom := by
  apply (forgetSeqAdj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, ← Category.comp_id ((vTensorIso _).hom.app X)]
  erw [vTensorIso_homEquiv]
  rw [← Category.comp_id ((ρ_ (forgetSeqLeft.obj X)).inv ≫ _), forgetSeqAdj_homEquiv_unitor]
  refine congrArg (fun z => tX X ≫ z) (Spectrum.hom_ext fun n => ?_)
  rw [pVTensorEquiv_f, vTensorEquiv_f]
  dsimp only [pKapX, kapX, pKap, kap, pointFree, pointP, Mk, plusP]
  rfl

/-- **The image of the sequential vertex inclusion is the internal cone base.** -/
theorem symIncl_θ (A : Spectrum.{0}) :
    StableAdams.IntervalObjectMappingCone.coneBase StableAdams.IntervalObjectMappingCone.intervalSpectrum (StableAdams.IntervalObjectMappingCone.intervalEnd 0)
        (StableAdams.IntervalObjectMappingCone.intervalEnd 1) (forgetSeqLeft.obj A) ≫ (θ (forgetSeqLeft.obj A)).hom =
      StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.symIncl A := by
  have h1 := vTensorIso_natK A e0'
  have h2 := vT_unit A
  have h3 : StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.symIncl A =
      forgetSeqLeft.map (tX A) ≫ forgetSeqLeft.map (tensorMapK A e0') ≫
        (vTensorIso StableAdams.SequentialMappingCone.SequentialCone.pointedInterval).hom.app A := by
    rw [StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.symIncl, StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.coneTensorIso,
      ← Category.assoc, ← Functor.map_comp, ← inclusion_eq]
    rfl
  rw [coneBase_θ, h3, h1, reassoc_of% h2]

/-! ### The cone collapse -/

/-- The sequential cone quotient through `F₀`, as a port map `(Δ[1], 1) ⟶ S¹`. -/
abbrev ω : P ⟶ PointedSSet.circle :=
  PointedSSet.fromSimplicialPointed.map StableAdams.SequentialMappingCone.SequentialCone.intervalQuot ≫ circlePointIso.hom

theorem θ_collapse (X : SymmetricSpectrum) :
    (θ X).hom ≫ X ◁ (freeSpectrum 0).map ω =
      coneCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) X ≫ (CofBdry.suspTensorIso X).hom := by
  apply pushout.hom_ext
  · change conePath intervalSpectrum (intervalEnd 1) X ≫ _ = conePath intervalSpectrum (intervalEnd 1) X ≫ _
    rw [conePath_θ_assoc, ← MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp, ν_circle,
      coneCollapse_path_assoc, CofBdry.suspTensorIso_path]
  · exact (isZero_zero _).eq_of_src _ _

/-! ### The cone comparison `V (mappingCone j) ≅ C(V j)` -/

variable {A₀ B₀ : Spectrum.{0}} (j : A₀ ⟶ B₀)

theorem cmp_pushout :
    IsPushout (forgetSeqLeft.map j)
      (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (forgetSeqLeft.obj A₀))
      (pushout.inl (forgetSeqLeft.map j) (StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.symIncl A₀))
      ((θ _).hom ≫ pushout.inr (forgetSeqLeft.map j) (StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.symIncl A₀)) := by
  refine (IsPushout.of_hasPushout (forgetSeqLeft.map j)
    (StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.symIncl A₀)).of_iso (Iso.refl _) (Iso.refl _) (θ _).symm
    (Iso.refl _) (by simp) ?_ (by simp) (by simp)
  rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, ← symIncl_θ, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `C(V j) ≅ V B₀ ⊔_{V A₀} (V A₀ ⊗ F₀ I)`. -/
def cmpIso : attachedCone intervalSpectrum (intervalEnd 0) (intervalEnd 1) (forgetSeqLeft.map j) ≅
    StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.symMappingCone j :=
  (IsPushout.of_hasPushout _ _).isoIsPushout _ _ (cmp_pushout j)

@[reassoc] theorem cmpIso_inl :
    attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (forgetSeqLeft.map j) ≫ (cmpIso j).hom =
      pushout.inl (forgetSeqLeft.map j) (StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.symIncl A₀) :=
  IsPushout.inl_isoIsPushout_hom _ _ _ _

@[reassoc] theorem cmpIso_inr :
    pushout.inr (forgetSeqLeft.map j) (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (forgetSeqLeft.obj A₀)) ≫
      (cmpIso j).hom =
      (θ _).hom ≫ pushout.inr (forgetSeqLeft.map j) (StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.symIncl A₀) :=
  IsPushout.inr_isoIsPushout_hom _ _ _ _

/-- **`V (mappingCone j) ≅ C(V j)`**, the actual sequential mapping cone against the internal one. -/
def κC : forgetSeqLeft.obj (StableAdams.SequentialMappingCone.SequentialCone.mappingCone j) ≅
    attachedCone intervalSpectrum (intervalEnd 0) (intervalEnd 1) (forgetSeqLeft.map j) :=
  StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.vMappingConeIso j ≪≫ (cmpIso j).symm

@[reassoc] theorem κC_base :
    forgetSeqLeft.map (pushout.inl j (StableAdams.SequentialMappingCone.SequentialCone.inclusion A₀)) ≫ (κC j).hom =
      attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (forgetSeqLeft.map j) := by
  rw [κC, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.inl_vMappingConeIso, Iso.comp_inv_eq, cmpIso_inl]

/-- `V (Σ X) ≅ Σ (V X)`: `vSuspensionIso` and the internal `suspension ≅ − ⊗ F₀S¹`. -/
def κS (X : Spectrum.{0}) :
    forgetSeqLeft.obj (StableAdams.SequentialMappingCone.SequentialCone.suspension X) ≅
      suspension intervalSpectrum (intervalEnd 0) (intervalEnd 1) (forgetSeqLeft.obj X) :=
  vSuspensionIso.app X ≪≫ (CofBdry.suspTensorIso (forgetSeqLeft.obj X)).symm

/-- The internal suspension as a functor. -/
def symSuspF : SymmetricSpectrum ⥤ SymmetricSpectrum where
  obj X := suspension intervalSpectrum (intervalEnd 0) (intervalEnd 1) X
  map f := CofBdry.suspMap f
  map_id X := by
    rw [← cancel_mono (CofBdry.suspTensorIso X).hom, CofBdry.suspTensorIso_natural, id_whiskerRight,
      Category.comp_id, Category.id_comp]
  map_comp f g := by
    rw [← cancel_mono (CofBdry.suspTensorIso _).hom, Category.assoc, CofBdry.suspTensorIso_natural,
      CofBdry.suspTensorIso_natural, reassoc_of% CofBdry.suspTensorIso_natural, comp_whiskerRight]

/-- `− ⊗ F₀S¹ ≅ Σ` (internal). -/
def suspNatIso : symmetricSuspension ≅ symSuspF :=
  NatIso.ofComponents (fun X => (CofBdry.suspTensorIso X).symm) (fun {X Y} f => by
    change f ▷ (freeSpectrum 0).obj PointedSSet.circle ≫ (CofBdry.suspTensorIso Y).inv =
      (CofBdry.suspTensorIso X).inv ≫ CofBdry.suspMap f
    rw [Iso.eq_inv_comp, ← Category.assoc, ← CofBdry.suspTensorIso_natural, Category.assoc, Iso.hom_inv_id,
      Category.comp_id])

/-- `V ∘ Σ ≅ Σ ∘ V`. -/
def κSNat : StableAdams.SequentialMappingCone.SequentialCone.suspensionFunctor ⋙ forgetSeqLeft ≅ forgetSeqLeft ⋙ symSuspF :=
  vSuspensionIso ≪≫ Functor.isoWhiskerLeft forgetSeqLeft suspNatIso

theorem κSNat_app (X : Spectrum.{0}) : κSNat.app X = κS X := rfl

theorem κS_natural {X Y : Spectrum.{0}} (f : X ⟶ Y) :
    forgetSeqLeft.map (StableAdams.SequentialMappingCone.SequentialCone.suspensionFunctor.map f) ≫ (κS Y).hom =
      (κS X).hom ≫ CofBdry.suspMap (forgetSeqLeft.map f) :=
  κSNat.hom.naturality f

theorem V_zero_comp {X Y : SymmetricSpectrum} (a : X ⟶ forgetSeqLeft.obj (Spectrum.zero : Spectrum.{0}))
    (b : forgetSeqLeft.obj (Spectrum.zero : Spectrum.{0}) ⟶ Y) : a ≫ b = 0 :=
  (LesTarget.vZero_isZero.eq_of_src b 0).symm ▸ comp_zero


/-! ### The collapse square -/

theorem vSusp_app (X : Spectrum.{0}) : vSuspensionIso.hom.app X =
    (vTensorIso ptCircle).hom.app X ≫ forgetSeqLeft.obj X ◁ circleFreeIso.hom := rfl

theorem quotient_V (A₀ : Spectrum.{0}) :
    forgetSeqLeft.map (StableAdams.SequentialMappingCone.SequentialCone.quotient A₀) ≫ vSuspensionIso.hom.app A₀ =
      (StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.coneTensorIso A₀).hom ≫
        forgetSeqLeft.obj A₀ ◁ (freeSpectrum 0).map ω := by
  rw [vSusp_app]
  have h := vTensorIso_natK A₀ StableAdams.SequentialMappingCone.SequentialCone.intervalQuot
  have e : forgetSeqLeft.map (StableAdams.SequentialMappingCone.SequentialCone.quotient A₀) =
      forgetSeqLeft.map (tensorMapK A₀ StableAdams.SequentialMappingCone.SequentialCone.intervalQuot) := rfl
  rw [e, ← Category.assoc, h, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.coneTensorIso, Iso.app_hom, ω, Functor.map_comp, circleFreeIso,
    Functor.mapIso_hom]


theorem vMC_inl : pushout.inl (forgetSeqLeft.map j) (StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.symIncl A₀) ≫
    (StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.vMappingConeIso j).inv =
    forgetSeqLeft.map (pushout.inl j (StableAdams.SequentialMappingCone.SequentialCone.inclusion A₀)) := by
  rw [Iso.comp_inv_eq, StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.inl_vMappingConeIso]

theorem vMC_inr : pushout.inr (forgetSeqLeft.map j) (StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.symIncl A₀) ≫
    (StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.vMappingConeIso j).inv =
    (StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.coneTensorIso A₀).inv ≫
      forgetSeqLeft.map (pushout.inr j (StableAdams.SequentialMappingCone.SequentialCone.inclusion A₀)) := by
  rw [Iso.comp_inv_eq]
  exact (StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.inr_vMappingConeIso j).symm

theorem cmp_inl_inv : pushout.inl (forgetSeqLeft.map j) (StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.symIncl A₀) ≫
    (cmpIso j).inv = attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (forgetSeqLeft.map j) := by
  rw [Iso.comp_inv_eq, cmpIso_inl]

theorem cmp_inr_inv : pushout.inr (forgetSeqLeft.map j) (StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.symIncl A₀) ≫
    (cmpIso j).inv = (θ _).inv ≫ pushout.inr (forgetSeqLeft.map j)
      (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (forgetSeqLeft.obj A₀)) := by
  rw [Iso.comp_inv_eq, Category.assoc, cmpIso_inr, Iso.inv_hom_id_assoc]

theorem κS_hom (X : Spectrum.{0}) : (κS X).hom = vSuspensionIso.hom.app X ≫ (CofBdry.suspTensorIso _).inv := rfl

theorem coll_inl : pushout.inl j (StableAdams.SequentialMappingCone.SequentialCone.inclusion A₀) ≫
    StableAdams.SequentialMappingCone.SequentialCone.mappingConeCollapse j =
      Spectrum.toZero B₀ ≫ Spectrum.fromZero (StableAdams.SequentialMappingCone.SequentialCone.suspension A₀) :=
  pushout.inl_desc _ _ _

theorem coll_inr : pushout.inr j (StableAdams.SequentialMappingCone.SequentialCone.inclusion A₀) ≫
    StableAdams.SequentialMappingCone.SequentialCone.mappingConeCollapse j = StableAdams.SequentialMappingCone.SequentialCone.quotient A₀ :=
  pushout.inr_desc _ _ _

theorem att_inr {A B : SymmetricSpectrum} (h : A ⟶ B) :
    pushout.inr h (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) A) ≫
      attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) h =
        coneCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) A :=
  pushout.inr_desc _ _ _

/-- **The collapse square**: `V` of the actual sequential Puppe collapse is the internal collapse of `V j`. -/
theorem κC_collapse :
    forgetSeqLeft.map (StableAdams.SequentialMappingCone.SequentialCone.mappingConeCollapse j) ≫ (κS A₀).hom =
      (κC j).hom ≫ attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) (forgetSeqLeft.map j) := by
  rw [← cancel_epi (StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.vMappingConeIso j).inv]
  have hκ : (StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor.vMappingConeIso j).inv ≫ (κC j).hom = (cmpIso j).inv := by
    simp [κC]
  rw [reassoc_of% hκ]
  apply pushout.hom_ext
  · rw [reassoc_of% vMC_inl, reassoc_of% cmp_inl_inv, attachedCollapse_base, ← Functor.map_comp_assoc, coll_inl,
      Functor.map_comp, Category.assoc, V_zero_comp]
  · rw [reassoc_of% vMC_inr, reassoc_of% cmp_inr_inv, att_inr, ← Functor.map_comp_assoc, coll_inr, κS_hom,
      reassoc_of% quotient_V, Iso.inv_hom_id_assoc, Iso.eq_inv_comp, ← Category.assoc, θ_collapse, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
end StableAdams.AlgebraicPermutativeCategories.CoefProduct.ConeV
