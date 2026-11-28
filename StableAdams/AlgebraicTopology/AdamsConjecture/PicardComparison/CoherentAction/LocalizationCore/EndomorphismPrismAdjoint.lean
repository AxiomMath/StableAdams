module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.EndomorphismPrism
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Iso
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain StableAdams.SectionedFibrationClassification.StrPrism
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SmashingLocalization StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private hom from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.EndomorphismPrism
variable {O : Type 1} [EnrichedCategory SSet.{1} O] (Y : O) {K : SSet.{1}}
open StableAdams.SectionedFibrationClassification.Univ.CohCmpU
open StableAdams.SectionedFibrationClassification.CoherentMapRes
private theorem one_obj {C : Type*} [Category* C] {Y : C} (a : Y ⟶ Y) (i : Fin 2) :
    (ComposableArrows.mk₁ a).obj i = Y := by fin_cases i <;> rfl

private theorem one_map {C : Type*} [Category* C] {Y : C} (a : Y ⟶ Y) (i j : Fin 2) (h : i ≤ j) :
    HEq ((ComposableArrows.mk₁ a).map (homOfLE h)) (if i = j then 𝟙 Y else a) := by
  fin_cases i <;> fin_cases j <;> first
  | exact HEq.rfl
  | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h)

theorem raisedEndEdgePrism_eq_eD (a : K ⟶ hom Y) :
    raisedEndEdgePrism Y a = (a ▷ Δ[1]) ≫ eD (constSimplex Y 0) (constSimplex Y 0) ≫ eta := by
  unfold raisedEndEdgePrism
  rw [← Category.assoc]
  congr 1
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun w => ?_)
  let v : Lvl O U.unop.len := ⟨Y⟩
  let b : v ⟶ v := a.app U w.1
  let t := SSet.stdSimplex.objEquiv w.2
  refine Functor.hext (fun i => (one_obj b (t.toOrderHom i)).symm) fun i j f => ?_
  exact (one_map b (t.toOrderHom i) (t.toOrderHom j) (t.toOrderHom.monotone (leOfHom f))).symm

theorem raisedEndEdgePrism_adjoint (a : K ⟶ hom Y) (h0 h1) :
    adjF (raisedEndEdgePrism Y a) (constSimplex Y 0) (constSimplex Y 0) h0 h1 =
      a ≫ cMap (constSimplex Y 0) (constSimplex Y 0) := by
  rw [cMap_eq]
  apply adj_of_eq
  rw [comp_whiskerRight, Category.assoc, Gamma_two, raisedEndEdgePrism_eq_eD]

private theorem raised_eq_Gamma (a : K ⟶ hom Y) :
    raisedEndEdgePrism Y a = ((a ≫ oneArr (constSimplex Y 0) (constSimplex Y 0)) ▷ Δ[1]) ≫
      Gamma (str2 (vo (constSimplex Y 0)) (vo (constSimplex Y 0))) := by
  rw [comp_whiskerRight, Category.assoc, Gamma_two, raisedEndEdgePrism_eq_eD]

def raisedEndAdjoint (a : K ⟶ hom Y) :=
  let e := ends_of_eq (constSimplex Y 0) (constSimplex Y 0) a (raised_eq_Gamma Y a)
  adjF (raisedEndEdgePrism Y a) (constSimplex Y 0) (constSimplex Y 0) e.1 e.2

open private Y from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
open private j I z x from StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.AutomorphismCoreAdjoint
open private kan qcat from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
open StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.MappingSpace StableAdams.SectionedFibrationClassification.CoherentMapRes
open StableAdams.ConnectiveComplexKTheory.SymStab (centralModelStructure)
attribute [local instance] symSimplicial
variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem nativeMayRaisedReflectedPrism_coreAdjoint (p m : ℕ) :
    letI := centralModelStructure p
    let B := StableAdams.EvenPicardSpectrum.MayRectification.nativePositiveCentralSquareObject X p m
    let Z : UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (NativeCentralBifSpectrum p) := (nativeCentralReflected p).obj B
    letI := kan p Z Z
    letI := qcat p
    raisedEndAdjoint Z (nativePositiveCentralEnrichedSingMap X p m) =
      nativePositiveCentralCoreLoopFamily X p m ≫ fmapPost (I (O := UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (NativeCentralBifSpectrum p))) (z Z) (z Z) ≫
        eqToHom (congrArg (fun t => FMap t t) (endAutBarToCore_ambient_vertex Z)) := by
  letI := centralModelStructure p
  exact (raisedEndEdgePrism_adjoint _ _ _ _).trans (nativePositiveCentralCoreLoopFamily_ambient X p m).symm

end StableAdams.EvenPicardSpectrum.MayRectification
