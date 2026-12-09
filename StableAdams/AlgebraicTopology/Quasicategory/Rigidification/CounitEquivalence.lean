module

public import StableAdams.AlgebraicTopology.SimplicialCategory.SingularRealizationReplacement
public import StableAdams.AlgebraicTopology.SimplicialNerve.ComponentCategory
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctorCoreTest
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.RightMappingSpace
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.EnrichedHomComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Converse locally Kan recognition

* `rmapPost_weak_of_t2`: for an enriched functor `F : C ⥤ D` between locally Kan simplicial
  categories whose coherent nerve `N_hc F` is a categorical equivalence (`CET.T2`), `N_hc F` is a
  weak equivalence on the coherent right mapping spaces (`CoherentMapRes.rmapPost`).
* **`weak_of_hcF_t2`** (converse of
  `CoherentNerveDwyerKanRecognition.isCatEquivJ_hcMap_of_isDKEquivalence`): such an `F` is a weak
  equivalence on every hom simplicial set.
* `weak_of_qMap_weak`: an enriched functor `G` of simplicial categories is a weak equivalence on a
  hom as soon as its homwise replacement `qMap G` is.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.AdjunctDwyerKanEquivalence

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ

section Converse

variable {C D : Type u} [Category.{u} C] [SimplicialCategory C] [Category.{u} D]
  [SimplicialCategory D] [hC : ∀ a b : C, SSet.KanComplex (sHom a b : SSet.{u})]
  [hD : ∀ a b : D, SSet.KanComplex (sHom a b : SSet.{u})]

/-- `N_hc F` weak on the coherent right mapping spaces, from `CET.T2`. -/
theorem rmapPost_weak_of_t2 (F : EnrichedFunctor SSet.{u} C D) (h : CET.T2 (CoherentNerveDwyerKanRecognition.hcF F))
    (x y : (SimplicialNerve C) _⦋0⦌) :
    SSetW.IsWeakEquivalence (CoherentMapRes.rmapPost (CoherentNerveDwyerKanRecognition.hcF F) x y) := by
  obtain ⟨g, ⟨A₁⟩, ⟨A₂⟩⟩ := h
  have hm := JInverseRightMappingSpace.mapR_weak_of_jInverse (CoherentNerveDwyerKanRecognition.hcF F) g A₁ A₂ x y
  have e := JInverseRightMappingSpace.mapR_rIso (CoherentNerveDwyerKanRecognition.hcF F) x y
  have h2 : SSetW.IsWeakEquivalence ((StableAdams.SectionedFibrationClassification.RPinch.rIso y x).hom ≫
      CoherentMapRes.rmapPost (CoherentNerveDwyerKanRecognition.hcF F) x y) := by
    rw [← e]; exact hm.comp (SSetW.isWeakEquivalence_of_isIso _)
  exact SSetW.IsWeakEquivalence.of_comp_right (SSetW.isWeakEquivalence_of_isIso _) h2

/-- **Converse locally Kan recognition**: if `N_hc F` is a categorical equivalence, `F` is weak on
every hom simplicial set. -/
theorem weak_of_hcF_t2 (F : EnrichedFunctor SSet.{u} C D) (h : CET.T2 (CoherentNerveDwyerKanRecognition.hcF F)) (a b : C) :
    SSetW.IsWeakEquivalence (F.map a b) := by
  have hn := Univ.CoherentCmpU.kappa_natural (O := C) (StandardLocalizationComparison.CohNerve.vt a)
    (StandardLocalizationComparison.CohNerve.vt b) F
  have hk := Univ.CoherentCmpU.kappa_weq (O := D)
    (CoherentMapRes.Hv F (StandardLocalizationComparison.CohNerve.vt a)) (CoherentMapRes.Hv F (StandardLocalizationComparison.CohNerve.vt b))
  have hk' := Univ.CoherentCmpU.kappa_weq (O := C) (StandardLocalizationComparison.CohNerve.vt a) (StandardLocalizationComparison.CohNerve.vt b)
  have hr := rmapPost_weak_of_t2 F h (StandardLocalizationComparison.CohNerve.vt a) (StandardLocalizationComparison.CohNerve.vt b)
  have h2 : SSetW.IsWeakEquivalence (F.map (CoherentMapRes.vo (StandardLocalizationComparison.CohNerve.vt a))
      (CoherentMapRes.vo (StandardLocalizationComparison.CohNerve.vt b)) ≫ Univ.CoherentCmpU.kappa
        (CoherentMapRes.Hv F (StandardLocalizationComparison.CohNerve.vt a)) (CoherentMapRes.Hv F (StandardLocalizationComparison.CohNerve.vt b))) := by
    rw [hn]; exact hk'.comp hr
  exact SSetW.IsWeakEquivalence.of_comp_left hk h2

end Converse

section Rig

/-- Two-out-of-three along the replacement unit: `G` is weak on a hom iff `Q G` is. -/
theorem weak_of_qMap_weak {C D : Type u} [Category.{u} C] [SimplicialCategory C] [Category.{u} D]
    [SimplicialCategory D] (G : EnrichedFunctor SSet.{u} C D) (a b : C)
    (h : SSetW.IsWeakEquivalence ((qMap G).map (toQ a) (toQ b))) :
    SSetW.IsWeakEquivalence (G.map a b) := by
  have e : G.map a b ≫ (unit D).map (G.obj a) (G.obj b) =
      (unit C).map a b ≫ (qMap G).map (toQ a) (toQ b) := by
    rw [qMap_map, unit_map, unit_map]
    exact η.naturality (G.map a b)
  have h2 : SSetW.IsWeakEquivalence (G.map a b ≫ (unit D).map (G.obj a) (G.obj b)) := by
    rw [e]; exact (unit_weak a b).comp h
  exact SSetW.IsWeakEquivalence.of_comp_left (unit_weak _ _) h2

end Rig

end StableAdams.GammaSpaceHomotopyTheory.AdjunctDwyerKanEquivalence
