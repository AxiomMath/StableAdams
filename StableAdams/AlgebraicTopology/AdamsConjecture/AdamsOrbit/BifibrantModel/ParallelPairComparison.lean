module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.AdamsOperation
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.IsoInvariance
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.PositiveEvenDegree
public import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.SequentialDerivedCoequalizer StableAdams.FreeSequentialSpectra StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open WalkingParallelPair WalkingParallelPairHom
open scoped StableAdams.ArithmeticFractureSquare.ParallelPairModel

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

open private group_iso from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.IsoInvariance
open private markedSpectrum from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.PositiveEvenDegree

/-- Equality in the stable localization of maps from a cofibrant spectrum
to a fibrant spectrum is witnessed on the specified simplicial tensor cylinder. -/
theorem stableTensorHomotopy_of_map_eq {E F : Stable.{1}} [IsCofibrant E] [IsFibrant F]
    {f g : E ⟶ F} (h : Ho.map f = Ho.map g) :
    ∃ H : Spectrum.tensor E interval ⟶ F,
      tensorEndpoint E 0 ≫ H = f ∧ tensorEndpoint E 1 ≫ H = g := by
  have homotopic : LeftHomotopyRel f g :=
    (@LeftHomotopyRel.iff_map_eq Stable.{1} _ _ _ _ Ho stableHo_isLocalization
      E F _ _ f g).2 h
  obtain ⟨P, hP, ⟨H⟩⟩ := homotopic.exists_very_good_cylinder
  let _ := hP
  have hzero : Spectrum.IsStrictCofibration (Spectrum.fromZero E) :=
    (cofibration_iff (C := Stable.{1}) _).1
      ((isCofibrant_iff_of_isInitial (C := Stable.{1}) (Spectrum.fromZero E)
        Spectrum.isInitialZero).1 inferInstance)
  have hc : Cofibration (endpoints E : (E ⨿ E : Stable.{1}) ⟶ _) :=
    (cofibration_iff (C := Stable.{1}) _).2 (endpoints_strict E hzero)
  have sq : CommSq P.i (endpoints E) P.π (StableAdams.HomotopyCoequalizerCylinder.intervalProjection E) := by
    constructor
    apply coprod.hom_ext
    · change coprod.inl ≫ coprod.desc P.i₀ P.i₁ ≫ P.π =
        coprod.inl ≫ coprod.desc (tensorEndpoint E 0) (tensorEndpoint E 1) ≫
          StableAdams.HomotopyCoequalizerCylinder.intervalProjection E
      simp only [coprod.inl_desc_assoc, Precylinder.i₀_π]
      exact (StableAdams.HomotopyCoequalizerCylinder.endpoint_projection (E : Spectrum.{1}) 0).symm
    · change coprod.inr ≫ coprod.desc P.i₀ P.i₁ ≫ P.π =
        coprod.inr ≫ coprod.desc (tensorEndpoint E 0) (tensorEndpoint E 1) ≫
          StableAdams.HomotopyCoequalizerCylinder.intervalProjection E
      simp only [coprod.inr_desc_assoc, Precylinder.i₁_π]
      exact (StableAdams.HomotopyCoequalizerCylinder.endpoint_projection (E : Spectrum.{1}) 1).symm
  refine ⟨sq.lift ≫ H.h, ?_, ?_⟩
  · have e := congrArg (fun t => coprod.inl ≫ t) sq.fac_left
    simp only [← Category.assoc, endpoints, coprod.inl_desc, Precylinder.inl_i] at e
    rw [← Category.assoc, e]
    exact H.h₀
  · have e := congrArg (fun t => coprod.inr ≫ t) sq.fac_left
    simp only [← Category.assoc, endpoints, coprod.inr_desc, Precylinder.inr_i] at e
    rw [← Category.assoc, e]
    exact H.h₁

private theorem cofibrantVertex (X : WalkingParallelPair ⥤ Stable.{1}) [IsCofibrant X] :
    IsCofibrant (X.obj zero) := by
  have hi : IsInitial ((⊥_ (WalkingParallelPair ⥤ Stable.{1})).obj zero) :=
    IsInitial.isInitialObj ((evaluation WalkingParallelPair Stable.{1}).obj zero) _ initialIsInitial
  exact (isCofibrant_iff_of_isInitial ((initial.to X).app zero) hi).2
    ((StableAdams.ArithmeticFractureSquare.ParallelPairModel.pairCofibration_iff (initial.to X)).1 inferInstance).1

private theorem cofibrantTarget (X : WalkingParallelPair ⥤ Stable.{1}) [IsCofibrant X] :
    IsCofibrant (X.obj one) := by
  let _ := cofibrantVertex X
  have : IsCofibrant (X.obj zero ⨿ X.obj zero) :=
    isCofibrant_of_cofibration (coprod.inl : X.obj zero ⟶ X.obj zero ⨿ X.obj zero)
  let _ := StableAdams.HomotopyCoequalizerCylinder.cofibrant_pairArrow X
  exact isCofibrant_of_cofibration (StableAdams.ArithmeticFractureSquare.ParallelPairModel.pairArrow X)

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

abbrev placMarkedPairReplacement : WalkingParallelPair ⥤ Stable.{1} :=
  replacementFunctor.obj (adamsPair (fractureAdamsOperation p q))

private abbrev ε := augmentation.app (adamsPair (fractureAdamsOperation p q))

private theorem ε_left :
    (placMarkedPairReplacement p q).map left ≫ (ε p q).app one = (ε p q).app zero :=
  ((ε p q).naturality left).trans (Category.comp_id _)

private theorem ε_right :
    (placMarkedPairReplacement p q).map right ≫ (ε p q).app one =
      (ε p q).app zero ≫ fractureAdamsOperation p q :=
  (ε p q).naturality right

variable (s : Ho.obj (markedSpectrum p q : Spectrum.{1}) ≅ Ho.obj (kuLocalRankPullback p : Spectrum.{1}))

private def strictTargetClass :
    Ho.obj ((placMarkedPairReplacement p q).obj one) ⟶ Ho.obj (placKuBifibrant p) :=
  Ho.map ((ε p q).app one) ≫ s.hom ≫ (placKuBifibrantIso p).inv

private theorem exists_pairTargetComparison :
    ∃ t : (placMarkedPairReplacement p q).obj one ⟶ placKuBifibrant p,
      Ho.map t = strictTargetClass p q s := by
  let _ := cofibrantTarget (placMarkedPairReplacement p q)
  exact stableHomotopyGroupMap_surjective_on_cofibrant_fibrant _ _ (strictTargetClass p q s)

/-- The strict target map of the marked replacement pair representing the specified source roof. -/
def placMarkedPairToKuComparison :
    (placMarkedPairReplacement p q).obj one ⟶ placKuBifibrant p :=
  (exists_pairTargetComparison p q s).choose

private theorem comparison_targetClass :
    Ho.map (placMarkedPairToKuComparison p q s) = strictTargetClass p q s :=
  (exists_pairTargetComparison p q s).choose_spec

theorem placMarkedPairToKuComparison_map :
    Ho.map (placMarkedPairToKuComparison p q s) ≫ (placKuBifibrantIso p).hom =
      Ho.map ((ε p q).app one) ≫ s.hom := by
  rw [comparison_targetClass]
  simp [strictTargetClass, Category.assoc]

theorem placMarkedPairToKuComparison_weak :
    IsStableWeakEquivalence (placMarkedPairToKuComparison p q s) := by
  have : IsIso (Ho.map ((ε p q).app one)) :=
    Localization.inverts Ho RelativeCategoryHammocks.stableWeakEquivalences _ (augmentation_stable _ one)
  have : IsIso (Ho.map (placMarkedPairToKuComparison p q s)) := by
    rw [comparison_targetClass]
    unfold strictTargetClass
    infer_instance
  intro d
  exact (stableHomotopyGroupHoMap_ofSpectrumMap d (placMarkedPairToKuComparison p q s)) ▸
    group_iso (asIso (Ho.map (placMarkedPairToKuComparison p q s))) d

theorem placMarkedPairToKuComparison_leftWeak :
    IsStableWeakEquivalence ((placMarkedPairReplacement p q).map left ≫
      placMarkedPairToKuComparison p q s) := by
  have h : RelativeCategoryHammocks.stableWeakEquivalences ((placMarkedPairReplacement p q).map left) := by
    have hOne : RelativeCategoryHammocks.stableWeakEquivalences ((ε p q).app one) := augmentation_stable _ one
    apply RelativeCategoryHammocks.stableWeakEquivalences.of_postcomp _ _ hOne
    rw [ε_left]
    exact augmentation_stable _ zero
  exact RelativeCategoryHammocks.stableWeakEquivalences.comp_mem _ _ h (placMarkedPairToKuComparison_weak p q s)

theorem placMarkedPairToKuComparison_right :
    Ho.map ((placMarkedPairReplacement p q).map right ≫ placMarkedPairToKuComparison p q s) =
      Ho.map (((placMarkedPairReplacement p q).map left ≫ placMarkedPairToKuComparison p q s) ≫
        placStrictConjAdams p q s) := by
  let l := (placMarkedPairReplacement p q).map left
  let r := (placMarkedPairReplacement p q).map right
  let t := placMarkedPairToKuComparison p q s
  let i := placKuBifibrantIso p
  let a := placStrictConjAdams p q s
  apply (cancel_mono i.hom).1
  have hL : Ho.map (l ≫ t) ≫ i.hom = Ho.map ((ε p q).app zero) ≫ s.hom := by
    rw [Ho.map_comp, Category.assoc]
    change Ho.map l ≫ (Ho.map t ≫ (placKuBifibrantIso p).hom) = _
    rw [placMarkedPairToKuComparison_map, ← Category.assoc, ← Ho.map_comp, ε_left]
  calc
    Ho.map (r ≫ t) ≫ i.hom = Ho.map ((ε p q).app zero) ≫ Ho.map (fractureAdamsOperation p q) ≫ s.hom := by
      rw [Ho.map_comp, Category.assoc]
      change Ho.map r ≫ (Ho.map t ≫ (placKuBifibrantIso p).hom) = _
      rw [placMarkedPairToKuComparison_map, ← Category.assoc, ← Ho.map_comp, ε_right,
        Ho.map_comp, Category.assoc]
    _ = Ho.map ((ε p q).app zero) ≫ s.hom ≫ hoConjugate (fractureAdamsOperation p q) s :=
      congrArg (Ho.map ((ε p q).app zero) ≫ ·) (hoConjugate_square (fractureAdamsOperation p q) s).symm
    _ = (Ho.map (l ≫ t) ≫ i.hom) ≫ hoConjugate (fractureAdamsOperation p q) s := by
      rw [hL, Category.assoc]
    _ = Ho.map (l ≫ t) ≫ (Ho.map a ≫ i.hom) :=
      (Category.assoc _ _ _).trans
        (congrArg (Ho.map (l ≫ t) ≫ ·) (placStrictConjAdams_comparison p q s).symm)
    _ = Ho.map ((l ≫ t) ≫ a) ≫ i.hom :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ i.hom) (Ho.map_comp (l ≫ t) a).symm)

/-- The actual right-hand cylinder of the marked replacement square. Its left
arrow already commutes strictly by using the composite of the left edge and target map. -/
theorem placMarkedPairToKuComparison_rightTensor :
    ∃ H : Spectrum.tensor ((placMarkedPairReplacement p q).obj zero) interval ⟶ placKuBifibrant p,
      tensorEndpoint ((placMarkedPairReplacement p q).obj zero) 0 ≫ H =
        (placMarkedPairReplacement p q).map right ≫ placMarkedPairToKuComparison p q s ∧
      tensorEndpoint ((placMarkedPairReplacement p q).obj zero) 1 ≫ H =
        ((placMarkedPairReplacement p q).map left ≫ placMarkedPairToKuComparison p q s) ≫
          placStrictConjAdams p q s := by
  let _ := cofibrantVertex (placMarkedPairReplacement p q)
  exact stableTensorHomotopy_of_map_eq (placMarkedPairToKuComparison_right p q s)

end StableAdams.PLocalStableAdamsConjecture
