module

import all Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Basic.Opposite
public import Batteries.Tactic.OpenPrivate
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.UnitSquareFamily
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.IdentityVertex
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily.OffBaseInjective
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SmashingLocalization

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
attribute [local irreducible] StableAdams.SmashingLocalization.symSimplicial

private def cutChain {C : Type*} [Category* C] (Y : C) (a : Y ⟶ Y) {n : ℕ} (cut : ⦋n⦌ ⟶ ⦋1⦌) :
    ComposableArrows C n where
  obj _ := Y
  map {i j} _ := if cut.toOrderHom i = cut.toOrderHom j then 𝟙 Y else a
  map_id _ := by simp
  map_comp {i j l} f g := by
    have h := cut.toOrderHom.monotone (leOfHom f)
    have h' := cut.toOrderHom.monotone (leOfHom g)
    generalize cut.toOrderHom i = u at *
    generalize cut.toOrderHom j = v at *
    generalize cut.toOrderHom l = w at *
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

private theorem cutChain_post {C D : Type*} [Category* C] [Category* D] (Y : C) (a : Y ⟶ Y) {n : ℕ}
    (cut : ⦋n⦌ ⟶ ⦋1⦌) (H : C ⥤ D) :
    cutChain Y a cut ⋙ H = cutChain (H.obj Y) (H.map a) cut := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change H.map (if _ then 𝟙 _ else a) = if _ then 𝟙 _ else H.map a
  split <;> simp_all

private theorem cutChain_pre {C : Type*} [Category* C] (Y : C) (a : Y ⟶ Y) {n r : ℕ}
    (cut : ⦋n⦌ ⟶ ⦋1⦌) (g : ⦋r⦌ ⟶ ⦋n⦌) :
    (SimplexCategory.toCat.map g).toFunctor ⋙ cutChain Y a cut = cutChain Y a (g ≫ cut) := rfl

variable {O : Type 1} [EnrichedCategory SSet.{0} O] (Y : O) {K : SSet.{1}}
private abbrev up := SSet.uliftFunctor.{1,0}
private abbrev hom (Y : O) := EnrichedCategory.Hom (V := SSet.{0}) Y Y

private theorem cutChain_const {C : Type*} [Category* C] (Y : C) (a : Y ⟶ Y) {n : ℕ} (cut : ⦋n⦌ ⟶ ⦋1⦌)
    (h : a = 𝟙 Y ∨ ∀ i j, cut.toOrderHom i = cut.toOrderHom j) :
    cutChain Y a cut = (Functor.const _).obj Y := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (if _ then 𝟙 Y else a) = 𝟙 Y
  rcases h with rfl | h
  · simp
  · rw [ite_eq_left (h _ _)]

open private B from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.UnitSquareFamily
open private K E from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
attribute [local instance] symSimplicial
variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

open private mark mark_raw vertex_val vertexParam from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
open private raw_one from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
open private unit from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily.OffBaseInjective
open private post pre from StableAdams.AlgebraicTopology.SimplicialNerve.EnrichedUnitSquares

private theorem pb_vertex_ext {A B C : SSet.{0}} (u : A ⟶ C) (v : B ⟶ C)
    {s t : (Limits.pullback u v) _⦋0⦌}
    (hs : (Limits.pullback.fst u v).app _ s = (Limits.pullback.fst u v).app _ t)
    (ht : (Limits.pullback.snd u v).app _ s = (Limits.pullback.snd u v).app _ t) : s = t := by
  apply SSet.yonedaEquiv.symm.injective
  apply Limits.pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hs
  · apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using ht

open private squareId_raw_app squareId_reflected_app from StableAdams.AlgebraicTopology.SimplicialNerve.EnrichedUnitSquares

open private Y from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization

private theorem sing_unit_vertex (m : ℕ) :
    unit X (m+1) (op ⦋0⦌) = TopCat.toSSetObj₀Equiv.symm (1 : StableAdams.ConnectiveComplexKTheory.ContData.SM X (m+1)) := by
  apply TopCat.toSSetObj₀Equiv.injective
  rw [Equiv.apply_symm_apply, TopCat.toSSetObj₀Equiv_apply]
  rfl

private theorem lid_down_bridge {M : Type 1} [Category.{0} M] [SimplicialCategory M]
    (P Q : ObjectProperty M) (Z : M) (hP : P Z) (R : SimplicialModelFunctionComplex.SimplicialFull M Q) (hR : R.obj = Z)
    (x : (up.obj (SimplicialCategory.sHom Z Z)).obj (op ⦋0⦌))
    (h : x = lid 0 (O := UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (SimplicialModelFunctionComplex.SimplicialFull M P))
      (ObjectProperty.FullSubcategory.mk Z hP)) :
    HEq x.down ((eId SSet.{0} R).app (op ⦋0⦌) PUnit.unit) := by
  obtain ⟨z, hz⟩ := R
  change z = Z at hR
  subst hR
  subst h
  rfl

private theorem reflected_unit_zero (p m : ℕ) :
    ((nativePositiveCentralEnrichedSingMap X p m).app _ (unit X (m+1) (op ⦋0⦌))).down =
      (eId SSet.{0} (nativeCentralCofReflect p (B X p m).base)).app _ PUnit.unit := by
  rw [sing_unit_vertex]
  exact eq_of_heq (lid_down_bridge _ _ (Lc p (E X m)) _ (nativeCentralCofReflect p (B X p m).base) rfl _
    (nativePositiveCentralEndAutVertex_one X p m))

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)] in
private theorem yoneda_mark_unit (m : ℕ) :
    SSet.yonedaEquiv (mark X (m := m) 1) = unit X (m+1) (op ⦋0⦌) := rfl

private theorem raw_vertex_bridge {M : Type 1} [Category.{0} M] [SimplicialCategory M]
    (Q : ObjectProperty M) (Z Z' : M) (hZ : Z' = Z) (R : SimplicialModelFunctionComplex.SimplicialFull M Q) (hR : R.obj = Z)
    {S : SSet.{1}} (N : S ⟶ SSet.uliftFunctor.{1,0}.obj (SimplicialCategory.sHom Z Z))
    (mk : (Δ[0] : SSet.{1}) ⟶ S) (pt : S.obj (op ⦋0⦌)) (hpt : SSet.yonedaEquiv mk = pt)
    (v : (Δ[0] : SSet.{1}) ⟶ SSet.uliftFunctor.{1,0}.obj (SimplicialCategory.sHom Z' Z'))
    (hv : HEq (mk ≫ N) v)
    (hy : SSet.yonedaEquiv v = ULift.up (SSet.yonedaEquiv (vertexParam ≫ eId SSet.{0} Z'))) :
    HEq (N.app (op ⦋0⦌) pt).down ((eId SSet.{0} R).app (op ⦋0⦌) PUnit.unit) := by
  obtain ⟨z, hz⟩ := R
  change z = Z at hR
  subst hR
  subst hZ
  cases eq_of_heq hv
  subst hpt
  rw [← SSet.yonedaEquiv_comp, hy]
  rfl

private theorem comp_down_heq {S : SSet.{1}} {A₀ T T' T'' : SSet.{0}}
    (F : S ⟶ SSet.uliftFunctor.{1,0}.obj A₀) (g : A₀ ⟶ T) (a : S ⟶ SSet.uliftFunctor.{1,0}.obj T)
    (h : F ≫ SSet.uliftFunctor.{1,0}.map g = a) (N : S ⟶ SSet.uliftFunctor.{1,0}.obj T')
    (hT : T = T') (haN : HEq a N) (g' : A₀ ⟶ T'') (hT'' : T = T'') (hg : HEq g g')
    (u : S.obj (op ⦋0⦌)) :
    HEq (g'.app _ ((F.app _ u).down)) ((N.app _ u).down) := by
  subst hT
  subst hT''
  cases eq_of_heq haN
  cases eq_of_heq hg
  subst h
  rfl

private theorem projectRaw_map_heq {C : Type 1} [Category.{0} C] [EnrichedOrdinaryCategory SSet.{0} C]
    {L : C → C} {η : ∀ x, x ⟶ L x} (x y : EnrichedUnitSquares.Ob L η) :
    HEq (EnrichedUnitSquares.projectRaw.map x y) (Limits.pullback.fst (post x y) (pre x y)) :=
  HEq.rfl

private theorem square_unit_zero (p m : ℕ) :
    ((nativePositiveCentralSquareFamily X p m).app _ (unit X (m+1) (op ⦋0⦌))).down =
      lid 0 (B X p m) := by
  apply pb_vertex_ext (post (B X p m) (B X p m)) (pre (B X p m) (B X p m))
  · refine Eq.trans ?_ (squareId_raw_app (B X p m) (op ⦋0⦌) PUnit.unit).symm
    have hy := (vertex_val _).trans (congrArg
      (fun f => ULift.up.{1} (SSet.yonedaEquiv (vertexParam ≫ f)))
      ((congrArg (eHomEquiv SSet.{0}) (raw_one X m)).trans (eHomEquiv_id SSet.{0} _)))
    have h1 := comp_down_heq (nativePositiveCentralSquareFamily X p m) _ _
      (nativePositiveCentralSquareFamily_raw X p m) (nativePositiveEnrichedSingMap X m)
      (congrArg (fun z : StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.SymmetricSpectrum =>
        SimplicialCategory.sHom z z) rfl) HEq.rfl
      (Limits.pullback.fst (post (B X p m) (B X p m)) (pre (B X p m) (B X p m)))
      (congrArg (fun r : NativeCofSpectrum => (r ⟶[SSet.{0}] r)) rfl)
      (projectRaw_map_heq _ _) (unit X (m+1) (op ⦋0⦌))
    have h2 := raw_vertex_bridge _ _ (E X m) rfl (B X p m).base rfl (nativePositiveEnrichedSingMap X m)
      (mark X 1) _ (yoneda_mark_unit X m) _ (heq_of_eq (mark_raw X (m := m) 1)) hy
    exact eq_of_heq (h1.trans h2)
  · apply Eq.trans _ (squareId_reflected_app (B X p m) (op ⦋0⦌) PUnit.unit).symm
    have e := congrArg (fun f => (f.app (op ⦋0⦌) (unit X (m+1) (op ⦋0⦌))).down)
      (nativePositiveCentralSquareFamily_reflected X p m)
    refine e.trans ?_
    exact reflected_unit_zero X p m

private theorem square_unit (p m n : ℕ) :
    ((nativePositiveCentralSquareFamily X p m).app _ (unit X (m+1) (op ⦋n⦌))).down =
      lid n (B X p m) := by
  let θ := (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
  have e := congrArg ULift.down ((nativePositiveCentralSquareFamily X p m).naturality_apply θ (unit X (m+1) (op ⦋0⦌)))
  change _ = (EnrichedUnitSquares.Hom (B X p m) (B X p m)).map θ _ at e
  refine e.trans ?_
  rw [square_unit_zero]
  exact (ConcreteCategory.congr_hom ((eId SSet.{0} (B X p m)).naturality θ) PUnit.unit).symm

open private C from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily

end StableAdams.EvenPicardSpectrum.MayRectification
