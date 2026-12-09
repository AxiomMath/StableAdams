module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.StabilizedComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar StableAdams.McDuffSegalGroupCompletion
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime] (q : ℕ)
private abbrev D := mayZeroSectionGammaGradeSeq (singularLocalTwoSphere p) ⋙
  SSet.homologyFunctor liftedIntegerCoefficient q

set_option backward.isDefEq.respectTransparency false in
theorem originalMayGrade_colimit_isIso_of_step (k : ℕ)
    (hs : ∀ j ≥ k, IsIso (SSet.homologyMap (mayZeroSectionGammaGradeTensorMap (singularLocalTwoSphere p) j)
      liftedIntegerCoefficient q)) :
    IsIso (colimit.ι (D p q) k) := by
  have hc : (D p q).IsEventuallyConstantFrom k := by
    intro j u
    have h := leOfHom u
    change IsIso ((D p q).map (homOfLE h))
    clear u
    induction j, h using Nat.le_induction with
    | base =>
      rw [show (homOfLE _ : k ⟶ k) = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
      infer_instance
    | succ j hj ih =>
      have step : IsIso ((D p q).map (homOfLE (Nat.le_succ j))) := by
        simp only [D, Functor.comp_map, mayZeroSectionGammaGradeSeq, Functor.ofSequence_map_homOfLE_succ]
        exact hs j hj
      rw [show (homOfLE _ : k ⟶ j+1) = homOfLE hj ≫ homOfLE (Nat.le_succ j) from rfl, Functor.map_comp]
      infer_instance
  exact hc.isIso_ι_of_isColimit (colimit.isColimit (D p q))

set_option backward.isDefEq.respectTransparency false in
theorem originalMayStabilizedGradeHomology_bijective_iff_of_colimit_isIso (k : ℕ)
    [hι : IsIso (colimit.ι (D p q) k)] :
    Function.Bijective (originalMayStabilizedGradeHomology p q) ↔
      IsIso (SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p k) liftedIntegerCoefficient q) := by
  rw [← ConcreteCategory.isIso_iff_bijective]
  have he := originalMayStabilizedGradeHomology_ι p q k
  let A := (originalMayGradeHomologyIso p k q).inv
  let B := SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p k) liftedIntegerCoefficient q
  let C := (strictEvenRankTranslationSeq_zeroIso p _ (originalMayStrictEvenRankOne_image_grade p) q).inv.app k
  have hA : IsIso A := (originalMayGradeHomologyIso p k q).isIso_inv
  have hC : IsIso C := ((strictEvenRankTranslationSeq_zeroIso p _ (originalMayStrictEvenRankOne_image_grade p) q).app k).isIso_inv
  change colimit.ι (D p q) k ≫ originalMayStabilizedGradeHomology p q = A ≫ B ≫ C at he
  change _ ↔ IsIso B
  constructor
  · intro h
    have H : IsIso (colimit.ι (D p q) k ≫ originalMayStabilizedGradeHomology p q) := inferInstance
    have H' : IsIso (A ≫ B ≫ C) := he ▸ H
    have H'' : IsIso (B ≫ C) := IsIso.of_isIso_fac_left (show A ≫ B ≫ C = _ from rfl)
    exact IsIso.of_isIso_fac_right (show B ≫ C = _ from rfl)
  · intro h
    exact IsIso.of_isIso_fac_left he

end StableAdams.EvenPicardSpectrum.MayRectification
