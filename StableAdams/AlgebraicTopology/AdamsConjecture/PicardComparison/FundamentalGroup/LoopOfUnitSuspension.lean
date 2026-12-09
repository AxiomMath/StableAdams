module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.LoopOfUnitRoof
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.SubdivisionLoop
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FaceChart
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RoofPowerOperators
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.EdgeFamily
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet

open CategoryTheory Simplicial Opposite Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData StableAdams.PicardCoreUnitCoordinate
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem common_chart {C : Type*} [Category* C]
    {A B S T A₀ B₀ D₀ A₁ B₁ D₁ : C}
    (r s : A ⟶ B) (u v : S ⟶ T) (r₀ : A₀ ⟶ B₀) (r₁ : A₁ ⟶ B₁)
    (c₀ : B₀ ≅ D₀) (c₁ : B₁ ≅ D₁)
    (hr : Arrow.mk r = Arrow.mk r₀) (hs : Arrow.mk s = Arrow.mk r₁)
    (hc : Arrow.mk c₀.hom = Arrow.mk c₁.hom)
    (hu : Arrow.mk (r₀ ≫ c₀.hom) = Arrow.mk u)
    (hv : Arrow.mk (r₁ ≫ c₁.hom) = Arrow.mk v) :
    ∃ (e : A = S) (j : B ≅ T),
      r ≫ j.hom = eqToHom e ≫ u ∧ s ≫ j.hom = eqToHom e ≫ v := by
  obtain ⟨hr₀, hr₁, hr⟩ := (Arrow.mk_eq_mk_iff r r₀).1 hr
  obtain ⟨hs₀, hs₁, hs⟩ := (Arrow.mk_eq_mk_iff s r₁).1 hs
  subst A₀ B₀ A₁ B₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hr hs
  subst r₀ r₁
  have eD : D₀ = D₁ := congrArg Arrow.right hc
  subst D₁
  have same : c₀ = c₁ := Iso.ext (Arrow.mk_injective _ _ hc)
  subst c₁
  obtain ⟨eS, eT, -⟩ := (Arrow.mk_eq_mk_iff (r ≫ c₀.hom) u).1 hu
  subst S T
  refine ⟨rfl, c₀, ?_, ?_⟩
  · simpa only [eqToHom_refl, Category.id_comp] using Arrow.mk_injective _ _ hu
  · simpa only [eqToHom_refl, Category.id_comp] using Arrow.mk_injective _ _ hv

private theorem common_chart_roof {C D : Type*} [Category* C] [Category* D] (Q : C ⥤ D)
    {A B S T : C} {r s : A ⟶ B} {u v : S ⟶ T} (e : A = S) (j : B ≅ T)
    (hr : r ≫ j.hom = eqToHom e ≫ u) (hs : s ≫ j.hom = eqToHom e ≫ v)
    [IsIso (Q.map r)] [IsIso (Q.map u)] :
    inv (Q.map r) ≫ Q.map s =
      (Q.mapIso j).hom ≫ inv (Q.map u) ≫ Q.map v ≫ (Q.mapIso j).inv := by
  have hr' : Q.map r ≫ Q.map j.hom = Q.map (eqToHom e) ≫ Q.map u := by
    rw [← Q.map_comp, ← Q.map_comp, hr]
  have hs' : Q.map s ≫ Q.map j.hom = Q.map (eqToHom e) ≫ Q.map v := by
    rw [← Q.map_comp, ← Q.map_comp, hs]
  apply (cancel_epi (Q.map r)).mp
  apply (cancel_mono (Q.map j.hom)).mp
  simp only [IsIso.hom_inv_id_assoc, Functor.mapIso_hom, Functor.mapIso_inv]
  calc
    Q.map s ≫ Q.map j.hom = Q.map (eqToHom e) ≫ Q.map v := hs'
    _ = (Q.map r ≫ Q.map j.hom) ≫ inv (Q.map u) ≫ Q.map v := by rw [hr', Category.assoc, IsIso.hom_inv_id_assoc]
    _ = (Q.map r ≫ Q.map j.hom ≫ inv (Q.map u) ≫ Q.map v ≫ Q.map j.inv) ≫ Q.map j.hom := by
      have cancel : Q.map j.inv ≫ Q.map j.hom = 𝟙 _ := (Q.mapIso j).inv_hom_id
      simp only [Category.assoc, cancel, Category.comp_id]
    _ = _ := by simp only [Category.assoc]

variable (p : ℕ) [Fact p.Prime] (m : ℕ)

private abbrev X := singularLocalTwoSphere p
private abbrev k := m + 1
private abbrev d : ℤ := 2 * (k m : ℤ)
private abbrev mark := selfEqRankBarCoreVertex p (k m)
private abbrev incl := selfEqRankBarSubdivisionInclude p (k m)
private abbrev sourceEdge (g : SM (X p) (k m)) := (selfEqRankBarSubdivisionLabelInitial p (k m) g).map (incl p m)
private abbrev targetEdge (g : SM (X p) (k m)) := (selfEqRankBarSubdivisionLabelTerminal p (k m) g).map (incl p m)
private abbrev raw₀ (g : SM (X p) (k m)) :=
  (fib1 (C := CofSp)).map (originalMaySubdivisionFamilyArrow p (k m) (sourceEdge p m g).edge)
private abbrev raw₁ (g : SM (X p) (k m)) :=
  (fib1 (C := CofSp)).map (originalMaySubdivisionParallelFamilyArrow p (k m) (sourceEdge p m g) (targetEdge p m g))
private abbrev nativeEdge (g : SM (X p) (k m)) :=
  selfEqRankBarSimplex (X p) (k m) (SSet.yonedaEquiv (selfEqRankMonoidLabelEdge (X p) (k m) g))
private abbrev groth (i : Fin 2) (g : SM (X p) (k m)) :=
  (mayOperatorBarGrothArrowAt (X p) (SimplexCategory.δ i) (nativeEdge p m g)).fiber (0 : Fin 1)
private abbrev chart (i : Fin 2) (g : SM (X p) (k m)) :=
  originalMayRankBarNativeFaceChart p m i g
private abbrev ev := nativePositiveEvaluation (X p) m

set_option backward.isDefEq.respectTransparency false in
private theorem localizedRoof (g : SM (X p) (k m)) :
    let Q := (cofLocW p).Q
    letI := originalMayRankBarFamilyInitial_Q_isIso p m g
    ∃ j : Q.obj (Arrow.mk (raw₀ p m g)).right ≅ Q.obj (Arrow.mk (ev p m)).right,
      inv (Q.map (raw₀ p m g)) ≫ Q.map (raw₁ p m g) =
        j.hom ≫ Q.map (nativePositiveSuspendedLabel (X p) g) ≫ j.inv := by
  let Q := (cofLocW p).Q
  let := originalMayRankBarFamilyInitial_Q_isIso p m g
  let := nativePositiveInitial_Q_isIso (X p) p m
  let := nativePositiveEvaluation_Q_isIso (X p) p m
  let c₀ := @asIso _ _ _ _ (chart p m 1 g).hom (originalMayRankBarNativeFaceChart_isIso p m 1 g)
  let c₁ := @asIso _ _ _ _ (chart p m 0 g).hom (originalMayRankBarNativeFaceChart_isIso p m 0 g)
  have same : Arrow.mk c₀.hom = Arrow.mk c₁.hom :=
    (Arrow.mk_eq _).trans ((originalMayRankBarNativeFaceChart_eq p m g).trans (Arrow.mk_eq _).symm)
  have first : Arrow.mk (groth p m 1 g ≫ c₀.hom) =
      Arrow.mk (nativePositiveInitial (X p) m) :=
    selfEqRankFamily_labelEdge_nativePositiveInitial (X p) g
  have last : Arrow.mk (groth p m 0 g ≫ c₁.hom) =
      Arrow.mk (nativePositiveTerminal (X p) g) :=
    selfEqRankFamily_labelEdge_nativePositiveTerminal (X p) g
  have rawFirst : Arrow.mk (raw₀ p m g) = Arrow.mk (groth p m 1 g) :=
    originalMayRankBarFamilyInitial_groth p m g
  have rawLast : Arrow.mk (raw₁ p m g) = Arrow.mk (groth p m 0 g) :=
    originalMayRankBarFamilyParallelTerminal_groth p m g
  obtain ⟨e, j, h₀, h₁⟩ := common_chart (raw₀ p m g) (raw₁ p m g)
    (nativePositiveInitial (X p) m) (nativePositiveTerminal (X p) g)
    (groth p m 1 g) (groth p m 0 g) c₀ c₁
    rawFirst rawLast same first last
  let J := Q.mapIso j ≪≫ asIso (Q.map (ev p m))
  refine ⟨J, (common_chart_roof Q e j h₀ h₁).trans ?_⟩
  have classEq := nativePositiveSubdivisionClass (X p) p g
  simpa only [J, Iso.trans_hom, Iso.trans_inv, asIso_hom, asIso_inv, Category.assoc] using
    congrArg (fun z => (Q.mapIso j).hom ≫ z ≫ (Q.mapIso j).inv) classEq

set_option backward.isDefEq.respectTransparency false in
/-- The actual positive-rank marked May π₁ map on a self-equivalence
label is the localized suspension spectrum of that same label. -/
theorem originalMayCoreLoopOfUnit_suspendedLabel (g : SM (X p) (k m)) :
    let Y : StableAdams.SectionedFibrationClassification.QCat.h2 (StableAdams.AlgebraicPermutativeCategories.PicardCore.fibre p) :=
      SSet.Truncated.HomotopyCategory₂.mk
        ((originalPicardDegreeToFibre p (d m)).app (op ⦋0⦌) (mark p m))
    let Q := (cofLocW p).Q
    ∃ i : (Φ p).obj Y ≅ Q.obj (Arrow.mk (ev p m)).right,
      (originalMayRankBarCorePiOneAut p m
        (originalMayCoreLoopOfUnit p m (originalMayPositiveLabelDegree p m g))).asIso.hom =
          i.hom ≫ Q.map (nativePositiveSuspendedLabel (X p) g) ≫ i.inv := by
  let := originalMayRankBarFamilyInitial_Q_isIso p m g
  obtain ⟨i, hi⟩ := originalMayCoreLoopOfUnit_familyRoof p m g
  obtain ⟨j, hj⟩ := localizedRoof p m g
  refine ⟨i ≪≫ j, hi.trans ?_⟩
  simpa only [Iso.trans_hom, Iso.trans_inv, Category.assoc] using
    congrArg (fun z => i.hom ≫ z ≫ i.inv) hj

end StableAdams.EvenPicardSpectrum.MayRectification
