module

import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.SectionInsertion
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.FiberInsertion
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.FractureDiagramScalar
public import StableAdams.AlgebraicTopology.Completion.Rational.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.SectionInsertion
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.SectionToActionBar
import StableAdams.AlgebraicTopology.SingularHomology.ULiftRational
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.NormalizerBar.FiberHomologyInjective
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.NormalizerActionHomology
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.Homology

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet StableAdams.SectionedFibrationClassification.ContArrowFunctor.nerveMap StableAdams.AlgebraicPermutativeCategories.realizedData StableAdams.SectionedFibrationClassification.KBar.KArrowCat.internalNerve

/-!
# The marked top class in the actual positive unary analytic section

The full support has one sphere coordinate. Its actual group of labels
acts trivially on homology and fixes the basepoint.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneNorm
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates StableAdams.SuspendedPowerMapDegree
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

namespace StableAdams.RankOneFiberDegree

open private unarySphereIsoAt from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.SectionInsertion

private abbrev unarySupport := nz rankOneSupport.carrier

private theorem unarySphereIsoAt_action (m : ℕ) {J : Fin 1 → ℕ}
    (hJ : J = fun _ => m + 1) (g : ∀ t, fixedSN.GP (J t)) :
    let label : PSN.GP (m + 1) := cast (congrArg (fun I : Fin 1 → ℕ => fixedSN.GP (I 0)) hJ) (g 0)
    (unarySphereIsoAt m hJ).hom ≫ analyticActionBarAct (anSphAct J unarySupport) g =
      positiveAnalyticSphereAction m label ≫ (unarySphereIsoAt m hJ).hom := by
  subst J
  apply NatTrans.ext
  funext s
  apply ConcreteCategory.hom_ext
  intro x
  funext k
  have hk : sEnum unarySupport k = (0 : Fin 1) := Subsingleton.elim _ _
  let u : fixedSN.XP (m + 1) s := x
  change actAn u (g (sEnum unarySupport k)) = actAn u (g 0)
  exact congrArg (fun t : Fin 1 => actAn u (g t)) hk

private theorem homology_action_unary (R : Type) [CommRing R] (d m : ℕ)
    (g : ∀ t, fixedSN.GP (vecI (positiveAnalyticUnaryGrade m) t)) :
    nH R d (TopCat.toSSet.map (SSet.toTop.map (diagSingMap
      (analyticActionBarAct (anSphAct (vecI (positiveAnalyticUnaryGrade m)) unarySupport) g)))) =
      𝟙 _ := by
  let J := vecI (positiveAnalyticUnaryGrade m)
  let hJ := positiveAnalyticUnaryGrade_vecI m
  let label : PSN.GP (m + 1) := cast (congrArg (fun I : Fin 1 → ℕ => fixedSN.GP (I 0)) hJ) (g 0)
  let F : (SimplexCategoryᵒᵖ ⥤ TopCat.{0}) ⥤ SSet.{0} :=
    (Functor.whiskeringRight _ _ _).obj TopCat.toSSet ⋙ bisimplicialDiag ⋙
      SSet.toTop ⋙ TopCat.toSSet
  let i := F.mapIso (positiveAnalyticUnarySphereIso m)
  let e := weakNormalizedHomologyIso R d i.hom (SSetW.isWeakEquivalence_of_isIso _)
  have hs : F.map (positiveAnalyticSphereAction m label) ≫ i.hom =
      i.hom ≫ F.map (analyticActionBarAct (anSphAct J unarySupport) g) := by
    exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (unarySphereIsoAt_action m hJ g).symm).trans (F.map_comp _ _))
  change nH R d (F.map (analyticActionBarAct (anSphAct J unarySupport) g)) = 𝟙 _
  apply (cancel_epi e.hom).mp
  change nH R d i.hom ≫ _ = nH R d i.hom ≫ 𝟙 _
  rw [← nH_comp, ← hs, nH_comp, Category.comp_id]
  have h : nH R d (F.map (positiveAnalyticSphereAction m label)) = 𝟙 _ :=
    positiveAnalyticSphereRawAction_realized_homology_id R d m label
  rw [h, Category.id_comp]

private theorem isZero_unary_lower (R : Type) [CommRing R] (m j : ℕ)
    (hj : 1 ≤ j) (hjd : j < 2 * (m + 1)) :
    Limits.IsZero (mathlibH R (SSet.toTop.obj (diagSing (anSphXG fixedSN
      (vecI (positiveAnalyticUnaryGrade m)) unarySupport))) j) := by
  let F : (SimplexCategoryᵒᵖ ⥤ TopCat.{0}) ⥤ TopCat.{0} :=
    (Functor.whiskeringRight _ _ _).obj TopCat.toSSet ⋙ bisimplicialDiag ⋙ SSet.toTop
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) j).obj (ModuleCat.of R R)
  exact (positiveAnalyticSphereRaw_lowerHomology_isZero R m j hj hjd).of_iso
    (H.mapIso (F.mapIso (positiveAnalyticUnarySphereIso m))).symm

private theorem unary_actionBar_homology_mono (R : Type) [CommRing R] (m : ℕ) :
    Mono (nH R (2 * (m + 1)) (diagSingMap
      (fibIncl (anSphAct (vecI (positiveAnalyticUnaryGrade m)) unarySupport)))) := by
  let J := vecI (positiveAnalyticUnaryGrade m)
  let F : (SimplexCategoryᵒᵖ ⥤ TopCat.{0}) ⥤ TopCat.{0} :=
    (Functor.whiskeringRight _ _ _).obj TopCat.toSSet ⋙ bisimplicialDiag ⋙ SSet.toTop
  let i := F.mapIso (positiveAnalyticUnarySphereIso m)
  let : PathConnectedSpace (F.obj (sphTop (m + 1))) := positiveAnalyticSphereRaw_pathConnected m
  let : PathConnectedSpace (SSet.toTop.obj (diagSing (anSphXG fixedSN J unarySupport))) :=
    (TopCat.homeoOfIso i).surjective.pathConnectedSpace (TopCat.homeoOfIso i).continuous
  let v (s : SimplexCategoryᵒᵖ) : (anSphXG fixedSN J unarySupport).obj s :=
    fun k => fixedSN.ptAn (J (sEnum unarySupport k)) s
  have hv {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) :
      (anSphXG fixedSN J unarySupport).map α (v s) = v t :=
    funext fun k => opAn_ptAn α
  have ha (s : SimplexCategoryᵒᵖ) (g : ∀ t, fixedSN.GP (J t)) :
      ((anSphAct J unarySupport).D.act s).act (v s) g = v s := by
    funext k
    let P := fixedSN
    let a := J (sEnum unarySupport k)
    let b := g (sEnum unarySupport k)
    change actAn (P.ptAn a s) b = P.ptAn a s
    apply (ptE _).injective
    rw [actAn, ptE_symm_apply, ptAn, ptE_symm_apply]
    exact basepointFixed_SN SpecC a s (ptE _ b)
  have hJ : ∀ t : Fin 1, J t = m + 1 := congrFun (positiveAnalyticUnaryGrade_vecI m)
  let : ∀ t : Fin 1, FirstCountableTopology (fixedSN.GP (J t)) := fun t => by
    rw [hJ t]
    exact fcPtN _
  let : ∀ t : Fin 1, T2Space (fixedSN.GP (J t)) := fun t => by
    rw [hJ t]
    exact inferInstanceAs (T2Space (Pt (NStr SpecC (m + 1))))
  exact analyticActionBar_fibIncl_homology_mono_of_section R (anSphAct J unarySupport)
    v hv ha (2 * (m + 1)) (by omega) (isZero_unary_lower R m)
    (homology_action_unary R _ m)

private theorem unary_insert_uncollapsed_ne_zero (m : ℕ) :
    nH ℚ (2 * (m + 1)) (diagSingMap (positiveAnalyticUnarySphereIso m).hom ≫
      analyticSphereProductInclE0an (vecI (positiveAnalyticUnaryGrade m)) unarySupport) ≠ 0 := by
  let d := 2 * (m + 1)
  let J := vecI (positiveAnalyticUnaryGrade m)
  let a := diagSingMap (positiveAnalyticUnarySphereIso m).hom
  let f := diagSingMap (fibIncl (anSphAct J unarySupport))
  let D : (SimplexCategoryᵒᵖ ⥤ TopCat.{0}) ⥤ SSet.{0} :=
    (Functor.whiskeringRight _ _ _).obj TopCat.toSSet ⋙ bisimplicialDiag
  have ha : IsIso a := D.map_isIso (positiveAnalyticUnarySphereIso m).hom
  let i := weakNormalizedHomologyIso ℚ d a (SSetW.isWeakEquivalence_of_isIso a)
  have hf : Mono (nH ℚ d f) := unary_actionBar_homology_mono ℚ m
  intro h
  have h' : nH ℚ d (a ≫ analyticSphereProductInclE0an J unarySupport ≫
      analyticSphereSectionToBar J unarySupport) = 0 := by
    rw [← Category.assoc, nH_comp, h, zero_comp]
  rw [analyticSphereProductInclE0an_bar, nH_comp] at h'
  have hz : i.hom ≫ nH ℚ d f = 0 := h'
  have he : i.hom = 0 := (cancel_mono (nH ℚ d f)).1 (by rw [hz, zero_comp])
  let e : NH ℚ d (diagSing (sphTop (m + 1))) ≅ ModuleCat.of ℚ ℚ :=
    positiveAnalyticSphereRaw_topHomologyIso ℚ m
  have hEq : e.inv ≫ i.hom ≫ i.inv ≫ e.hom = 0 := by
    simp only [he, zero_comp, comp_zero]
  rw [Iso.hom_inv_id_assoc, Iso.inv_hom_id] at hEq
  exact one_ne_zero (congrArg (fun h : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => h 1) hEq)

private theorem nH_ulift_rat_ne_zero {K L : SSet.{0}} (f : K ⟶ L) (d : ℕ)
    (h : nH ℚ d f ≠ 0) : nH Qu.{1} d (SSet.uliftFunctor.{1, 0}.map f) ≠ 0 := by
  intro hz
  let u := SSet.uliftFunctor.{1, 0}.map f
  have hu : SSet.homologyMap u ratCoeff1 d = 0 := by
    apply (cancel_mono (normalizedCoefficientHomologyIso Qu.{1} _ d).hom).1
    rw [normalizedCoefficientHomologyIso_natural, hz, comp_zero, zero_comp]
  have hn := ratHomUliftIso_natural f d
  change Ψ1.map (SSet.homologyMap u ratCoeff1 d) ≫ (ratHomUliftIso L d).hom =
    (ratHomUliftIso K d).hom ≫ Ψ0.map (SSet.homologyMap f ratCoeff d) at hn
  rw [hu, Ψ1.map_zero, zero_comp] at hn
  have ho : SSet.homologyMap f ratCoeff d = 0 := by
    apply Ψ0.map_injective
    apply (cancel_epi (ratHomUliftIso K d).hom).1
    rw [← hn, Ψ0.map_zero, comp_zero]
  have hn := normalizedCoefficientHomologyIso_natural ℚ f d
  rw [ho, zero_comp] at hn
  exact h ((cancel_epi (normalizedCoefficientHomologyIso ℚ K d).hom).1 (by
    rw [← hn, comp_zero]))

set_option backward.isDefEq.respectTransparency false in
/-- The marked sphere gives a nonzero top rational homology class in the
actual lifted analytic total section. -/
theorem positiveAnalyticUnaryInclRigSU_rational_ne_zero (m : ℕ) :
    nH Qu.{1} (2 * (m + 1)) (positiveAnalyticUnaryInclRigSU m) ≠ 0 := by
  let d := 2 * (m + 1)
  let J := vecI (positiveAnalyticUnaryGrade m)
  let a := diagSingMap (positiveAnalyticUnarySphereIso m).hom
  let j := analyticSphereProductInclE0an J unarySupport
  let f := a ≫ j
  let U := SSet.uliftFunctor.{1, 0}
  let e : ((rigSObjAnU.X.sec 1 (positiveAnalyticUnaryGrade m)).obj rankOneSupport) ≅
      U.obj (E0an.obj (rigC PZ CT hRT J unarySupport)) :=
    collapseIsoOfNot (positiveAnalyticUnaryGrade_ne_zero m)
      ((E0an ⋙ idU).obj (rigC PZ CT hRT J unarySupport))
  intro h
  have he : positiveAnalyticUnaryInclRigSU m ≫ e.hom = U.map f := by
    change (U.map a ≫ U.map j ≫ e.inv) ≫ e.hom = U.map (a ≫ j)
    calc
      _ = U.map a ≫ U.map j := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = _ := (U.map_comp a j).symm
  apply nH_ulift_rat_ne_zero f d (unary_insert_uncollapsed_ne_zero m)
  rw [← he, nH_comp, h, zero_comp]

open private analyticUnarySection analyticUnaryPower from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.FiberInsertion
open private markedAnalyticRationalBase_simplyConnected from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.FractureDiagramScalar

end StableAdams.RankOneFiberDegree
