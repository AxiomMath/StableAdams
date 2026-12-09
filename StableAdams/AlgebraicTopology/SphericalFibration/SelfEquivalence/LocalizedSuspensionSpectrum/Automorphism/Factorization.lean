module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitSquare
public import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.Automorphisms
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
import all StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitSquare
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.HammockEnrichment
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.PiZeroMapVertex
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LabelWeakEquivalence
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Vertices

@[expose] public section

open CategoryTheory HomotopicalAlgebra Opposite Simplicial MonoidalCategory SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0 StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.StrPrism
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.ConnectiveComplexKTheory.SymStab (centralModelStructure levelW_le_WJp)
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
attribute [local instance] symSimplicial
open private E K up rawLabel vertexParam from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
open private centralReflectedObject from StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitSquare

set_option backward.isDefEq.respectTransparency false
variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
private abbrev Y (p m : ℕ) : UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (NativeCentralBifSpectrum p) :=
  centralReflectedObject p ⟨E X m, (asCofSpectrum (PtTop.sing (commonRealPointed X m))).property⟩

private theorem iso_of_post {C : Type*} [Category* C] {c : C} (f : c ⟶ c)
    (hf : Function.Bijective (fun g : c ⟶ c => g ≫ f)) : IsIso f := by
  obtain ⟨g,h⟩ := hf.2 (𝟙 c)
  change g ≫ f = 𝟙 c at h
  refine ⟨g, hf.1 ?_, h⟩
  change (f ≫ g) ≫ f = 𝟙 c ≫ f
  rw [Category.assoc, h, Category.comp_id, Category.id_comp]

private theorem post_vertex {M : Type 1} [Category.{0} M] [SimplicialCategory M]
    {Z A B : M} (f : A ⟶ B) (w : (sHom Z A) _⦋0⦌) :
    lcomp 0 (O := M) w ((eHomEquiv SSet.{0} f).app _ PUnit.unit) =
      (((sHomFunctor M).obj (op Z)).map f).app _ w := rfl

private theorem iso_strict {M : Type 1} [Category.{0} M] [ModelCategory M] [SimplicialCategory M] (B : McfS M) (f : B.obj ⟶ B.obj)
    (hw : SSetW.IsWeakEquivalence (((sHomFunctor M).obj (op B.obj)).map f)) :
    let Y : UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (McfS M) := B
    IsIso (mk0 (a := Y) (b := Y) (ULift.up ((eHomEquiv SSet.{0} f).app _ PUnit.unit))) := by
  let Y : UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (McfS M) := B
  let post := ((sHomFunctor M).obj (op B.obj)).map f
  have hb := (MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift.{1,0} post hw).bijective_mapπ₀
  apply iso_of_post
  let v : (Hm Y Y) _⦋0⦌ := ULift.up ((eHomEquiv SSet.{0} f).app _ PUnit.unit)
  have he : (fun c : toPi0 Y ⟶ toPi0 Y => c ≫ mk0 (a := Y) (b := Y) v) = SSet.mapπ₀ (up.map post) := by
    funext c
    obtain ⟨w,rfl⟩ := mk0_surjective c
    change mk0 (a := Y) (b := Y) w ≫ mk0 v = SSet.mapπ₀ (up.map post) (SSet.π₀.mk w)
    rw [mk0_comp, NerveToCoherentNaturality.mapπ₀_mk']
    apply congrArg SSet.π₀.mk
    change ULift.up _ = ULift.up _
    exact congrArg ULift.up (post_vertex (Z := B.obj) f w.down)
  exact (congrArg Function.Bijective he).mpr hb

private theorem iso_vertexRep {M : Type 1} [Category.{0} M] [ModelCategory M] [SimplicialCategory M]
    {O : Type 1} [EO : EnrichedCategory SSet.{1} O] (B' : O) (B : McfS M) {A₁ A₂ : M}
    (f : A₁ ⟶ A₁) (v : (up.obj (sHom A₂ A₂)) _⦋0⦌) (h₁ : A₁ = A₂) (h₂ : A₂ = B.obj)
    (hO : (⟨UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (McfS M), UniverseGeneralHammockComparison.HamEnrU.instEnrichedULift, B⟩ :
      Σ (T : Type 1) (_ : EnrichedCategory SSet.{1} T), T) = ⟨O, EO, B'⟩)
    (hw : SSetW.IsWeakEquivalence (((sHomFunctor M).obj (op A₁)).map f))
    (hv : v = Eq.rec (motive := fun T _ => (up.obj (sHom T T)) _⦋0⦌)
      (ULift.up (SSet.yonedaEquiv (vertexParam ≫ eHomEquiv SSet.{0} f))) h₁) :
    IsIso (mk0 (a := B') (b := B')
      (Eq.rec (motive := fun pk _ =>
          (@EnrichedCategory.Hom SSet.{1} _ _ pk.1 pk.2.1 pk.2.2 pk.2.2) _⦋0⦌)
        (Eq.rec (motive := fun T _ => (up.obj (sHom T T)) _⦋0⦌) v h₂) hO)) := by
  cases hO
  subst h₁ h₂ hv
  exact iso_strict B f hw

private theorem vertex_iso (p m : ℕ) (x : (K X m) _⦋0⦌) :
    letI := centralModelStructure p
    IsIso (mk0 (O := UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (NativeCentralBifSpectrum p)) (a := Y X p m) (b := Y X p m)
      ((nativePositiveCentralEnrichedSingMap X p m).app _ x)) := by
  letI := centralModelStructure p
  let B : McfS SymmetricSpectrum := Y X p m
  haveI : IsCofibrant ((LcFun p).obj (E X m)) := B.property.1
  haveI : IsFibrant ((LcFun p).obj (E X m)) := B.property.2
  haveI : WeakEquivalence ((LcFun p).map (rawLabel X (TopCat.toSSetObj₀Equiv x))) :=
    (weakEquivalence_iff _).2 (levelW_le_WJp p _ (nativePositiveCentralLabel_levelW X p m _))
  exact iso_vertexRep (O := UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (NativeCentralBifSpectrum p))
    (EO := UniverseGeneralHammockComparison.HamEnrU.instEnrichedULift (C := NativeCentralBifSpectrum p)) (Y X p m) (Y X p m)
    ((LcFun p).map (rawLabel X (TopCat.toSSetObj₀Equiv x)))
    ((nativePositiveCentralEnrichedSingMap X p m).app _ x) rfl rfl rfl
    (PuncturedCellRetraction.SimplicialModelData.isWeakEquivalence_sHom_map (centralSMD p) _ _)
    (nativePositiveCentralEnrichedSingMap_vertexRep X p m x)

def nativePositiveCentralEnrichedEndAutFactor (p m : ℕ) :=
  letI := centralModelStructure p
  endAutFactor (Y X p m) (nativePositiveCentralEnrichedSingMap X p m) (vertex_iso X p m)

private theorem endAutFactor_ι_aux {M : Type 1} [Category.{0} M] [ModelCategory M] [SimplicialCategory M]
    {O : Type 1} [EO : EnrichedCategory SSet.{1} O] (B' : O) (B : McfS M) {A₂ : M} {K₀ : SSet.{1}}
    (g : K₀ ⟶ up.obj (sHom A₂ A₂)) (h₂ : A₂ = B.obj)
    (hO : (⟨UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (McfS M), UniverseGeneralHammockComparison.HamEnrU.instEnrichedULift, B⟩ :
      Σ (T : Type 1) (_ : EnrichedCategory SSet.{1} T), T) = ⟨O, EO, B'⟩)
    (hiso : ∀ k : K₀ _⦋0⦌, IsIso (mk0 (a := B') (b := B')
      ((Eq.rec (motive := fun pk _ =>
          K₀ ⟶ @EnrichedCategory.Hom SSet.{1} _ _ pk.1 pk.2.1 pk.2.2 pk.2.2)
        (Eq.rec (motive := fun T _ => K₀ ⟶ up.obj (sHom T T)) g h₂) hO).app (op ⦋0⦌) k))) :
    endAutFactor B'
        (Eq.rec (motive := fun pk _ =>
            K₀ ⟶ @EnrichedCategory.Hom SSet.{1} _ _ pk.1 pk.2.1 pk.2.2 pk.2.2)
          (Eq.rec (motive := fun T _ => K₀ ⟶ up.obj (sHom T T)) g h₂) hO) hiso ≫ (endAutSub B').ι =
      Eq.rec (motive := fun pk _ =>
          K₀ ⟶ @EnrichedCategory.Hom SSet.{1} _ _ pk.1 pk.2.1 pk.2.2 pk.2.2)
        (Eq.rec (motive := fun T _ => K₀ ⟶ up.obj (sHom T T)) g h₂) hO := by
  cases hO
  subst h₂
  rfl

theorem nativePositiveCentralEnrichedEndAutFactor_ι (p m : ℕ) :
    letI := centralModelStructure p
    nativePositiveCentralEnrichedEndAutFactor X p m ≫ (endAutSub (Y X p m)).ι =
      nativePositiveCentralEnrichedSingMap X p m :=
  letI := centralModelStructure p
  endAutFactor_ι_aux (O := UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (NativeCentralBifSpectrum p))
    (EO := UniverseGeneralHammockComparison.HamEnrU.instEnrichedULift (C := NativeCentralBifSpectrum p)) (Y X p m) (Y X p m)
    (nativePositiveCentralEnrichedSingMap X p m) rfl rfl (vertex_iso X p m)

end StableAdams.EvenPicardSpectrum.MayRectification
