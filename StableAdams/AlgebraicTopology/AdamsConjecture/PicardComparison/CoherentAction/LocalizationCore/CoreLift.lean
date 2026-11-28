module

import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
import all StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.AutomorphismCoreAdjoint
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.EndomorphismPrismAdjoint
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.EndomorphismPrism
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily.DiagonalSurjective

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain
open StableAdams.SectionedFibrationClassification.MappingSpace StableAdams.SectionedFibrationClassification.CoherentMapRes StableAdams.SectionedFibrationClassification.Univ.CohCmpU
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SmashingLocalization StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem prism_core_value {K Z : SSet.{1}} [Z.Quasicategory]
    (g : K ⊗ Δ[1] ⟶ Z) (z : (core Z : SSet.{1}) _⦋0⦌) (x : Z _⦋0⦌)
    (hx : (core Z).ι.app _ z = x) (b : K ⟶ FMap z z) (h0 h1)
    (h : adjF g x x h0 h1 = b ≫ fmapPost (core Z).ι z z ≫ eqToHom (congrArg (fun t => FMap t t) hx))
    {n : ℕ} (s : K _⦋n⦌) (α : (Δ[1] : SSet.{1}) _⦋n⦌) :
    g.app _ (s,α) ∈ (core Z).obj (op ⦋n⦌) := by
  subst x
  have e := congrArg (fun f => (f.app (op ⦋n⦌) s).1) h
  let idn := SSet.stdSimplex.objEquiv.{1}.symm (𝟙 ⦋n⦌)
  have v := congrArg (fun f => f.app (op ⦋n⦌) (idn,α)) e
  change g.app _ ((SSet.yonedaEquiv.symm s).app _ idn,α) =
    (((b.app _ s).1.app (op ⦋n⦌) (idn,α))).1 at v
  have hs : (SSet.yonedaEquiv.symm s).app _ idn = s := by
    exact SSet.yonedaEquiv.apply_symm_apply s
  rw [hs] at v
  rw [v]
  exact ((b.app _ s).1.app (op ⦋n⦌) (idn,α)).2

private theorem prism_core_read {K Z : SSet.{1}} [Z.Quasicategory]
    (g : K ⊗ Δ[1] ⟶ Z) (z : (core Z : SSet.{1}) _⦋0⦌) (x : Z _⦋0⦌)
    (hx : (core Z).ι.app _ z = x) (b : K ⟶ FMap z z) (h0 h1)
    (h : adjF g x x h0 h1 = b ≫ fmapPost (core Z).ι z z ≫ eqToHom (congrArg (fun t => FMap t t) hx))
    (γ : K ⊗ Δ[1] ⟶ (core Z : SSet.{1})) (hγ : γ ≫ (core Z).ι = g)
    (U : SimplexCategoryᵒᵖ) (s : K.obj U) :
    (SSet.yonedaEquiv.symm s ▷ Δ[1]) ≫ γ = (b.app U s).1 := by
  subst x
  apply (cancel_mono (core Z).ι).1
  rw [Category.assoc, hγ]
  exact congrArg (fun f => (f.app U s).1) h

private theorem rank_core_factor (X : PtSSet.{1}) (k : ℕ) {Z : SSet.{1}} [Z.Quasicategory]
    (f : selfEqRankSing X k ⟶ Z)
    (h : ∀ t, (selfEqRankMonoidBarEdgeFamily X k ≫ f).app (op ⦋1⦌)
      (t,SSet.stdSimplex.objEquiv.{1}.symm (𝟙 ⦋1⦌)) ∈ (core Z).obj (op ⦋1⦌)) :
    ∃ b : selfEqRankSing X k ⟶ (core Z : SSet.{1}), b ≫ (core Z).ι = f := by
  refine ⟨SSet.Subcomplex.lift f ?_,rfl⟩
  rintro U _ ⟨s,rfl⟩ θ
  rw [← f.naturality_apply]
  obtain ⟨t,ht⟩ := selfEqRankMonoidBarEdgeFamily_diagonal_surjective X k ((selfEqRankSing X k).map θ.op s)
  rw [← ht]
  exact isEquivEdge_of_core ⟨_,h t⟩

open private Y from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
open private I z x from StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.AutomorphismCoreAdjoint
open private kan qcat from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
open private raised_eq_Gamma from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.EndomorphismPrismAdjoint
open StableAdams.SectionedFibrationClassification.StrPrism StableAdams.ConnectiveComplexKTheory.SymStab
attribute [local instance] symSimplicial

private abbrev large (p : ℕ) := UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (NativeCentralBifSpectrum p)
private abbrev nerve (p : ℕ) := hcNerve.{1,1} (large p)
private abbrev toLarge (p : ℕ) :=
  DiscreteHc.hcMap (nativeCentralReflected p) ≫ (CoherentNerveUniverseLift.ulNerveIso.{0,1} (NativeCentralBifSpectrum p)).inv

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem nativeMayRawRankAction_reflectedCoreLift (p m : ℕ)
    (laws : NativeMayRawRankLabelLaws X m (nativePositiveEnrichedSingMap X m)) :
    letI := centralModelStructure p
    letI := qcat p
    ∃ (a : selfEqRankSing X (m+1) ⟶ hcNerve.{0,1} (NativeCentralUnitSquares p))
      (b : selfEqRankSing X (m+1) ⟶ (core (nerve p) : SSet.{1})),
      selfEqRankMonoidBarEdgeFamily X (m+1) ≫ a = nativeMayLoweredSquarePrism X p m ∧
      a ≫ nativeCentralRawNerve p = nativeMayRawRankAction (X := X) m laws ∧
      b ≫ (core (nerve p)).ι = a ≫ toLarge p ∧
      ∀ U s, (SSet.yonedaEquiv.symm s ▷ Δ[1]) ≫ selfEqRankMonoidBarEdgeFamily X (m+1) ≫ b =
        ((nativePositiveCentralCoreLoopFamily X p m).app U s).1 := by
  letI := centralModelStructure p
  letI := qcat p
  let Z := Y X p m
  letI := kan p Z Z
  let g := raisedEndEdgePrism Z (nativePositiveCentralEnrichedSingMap X p m)
  obtain ⟨a,ha,hr⟩ := nativeMayLoweredSquarePrism_lift X p m laws
  have he : selfEqRankMonoidBarEdgeFamily X (m+1) ≫ a ≫ toLarge p = g := by
    rw [← Category.assoc, ha, toLarge, ← Category.assoc, nativeMayLoweredSquarePrism_reflected,
      nativeMayLoweredEndPrism, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  obtain ⟨b,hb⟩ := rank_core_factor X (m+1) (a ≫ toLarge p) (by
    intro t
    rw [he]
    exact prism_core_value g (z Z) (x Z) (endAutBarToCore_ambient_vertex Z)
      (nativePositiveCentralCoreLoopFamily X p m) _ _ (nativeMayRaisedReflectedPrism_coreAdjoint X p m) _ _)
  refine ⟨a,b,ha,hr,hb,?_⟩
  have hγ : (selfEqRankMonoidBarEdgeFamily X (m+1) ≫ b) ≫ (core (nerve p)).ι = g := by
    rw [Category.assoc, hb, he]
  exact prism_core_read g (z Z) (x Z) (endAutBarToCore_ambient_vertex Z)
    (nativePositiveCentralCoreLoopFamily X p m) _ _ (nativeMayRaisedReflectedPrism_coreAdjoint X p m) _ hγ

end StableAdams.EvenPicardSpectrum.MayRectification
