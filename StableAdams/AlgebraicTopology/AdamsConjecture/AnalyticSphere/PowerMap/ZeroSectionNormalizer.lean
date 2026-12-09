module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.PowerMap.NormalizerCohomology
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.LabelProjection
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.NormalizerZeroSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.AnalyticPowerMap
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.FullSupportSection
import StableAdams.AlgebraicGeometry.GroupScheme.Normalizer.ComplexPoints
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.AnalyticNormalizerCoordinate
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet StableAdams.SectionedFibrationClassification.ContArrowFunctor.nerveMap StableAdams.AlgebraicPermutativeCategories.realizedData StableAdams.SectionedFibrationClassification.KBar.KArrowCat.internalNerve

/-!
# The analytic Adams map on the zero-support section

The analytic zero-support unary section at positive rank compares with
the selected singular bar of the semidirect normalizer. This comparison
intertwines the actual Adams map with coordinatewise power.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.BorelGroups StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.BarBorel StableAdams.ConnectiveComplexKTheory
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneNorm StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.PointNerve

private abbrev unaryRanks (m : ℕ) : Fin 1 → ℕ := fun _ => m + 1
private abbrev norm (m : ℕ) := Wreath (m + 1) ℂˣ

local instance : FirstCountableTopology ℂˣ :=
  polarHomeomorph.isEmbedding.firstCountableTopology

local instance : LocallyCompactSpace ℂˣ := units_locallyCompact_of_open

local instance (m : ℕ) : FirstCountableTopology (norm m) :=
  (wreathHomeomorphProd (n := m + 1) (G := ℂˣ)).isEmbedding.firstCountableTopology

private def normalizerCoord (m : ℕ) :
    anCompGroup fixedSN (unaryRanks m) ∅ ≃* norm m :=
  (MulEquiv.piUnique (fun t : {t : Fin 1 // t ∉ (∅ : Finset (Fin 1))} =>
    fixedSN.GP (unaryRanks m t.1))).trans (normCEquiv m)

private theorem continuous_normalizerCoord (m : ℕ) : Continuous (normalizerCoord m) :=
  (continuous_normCEquiv m).comp (continuous_apply _)

private theorem continuous_normalizerCoord_symm (m : ℕ) : Continuous (normalizerCoord m).symm :=
  (continuous_pi fun _ => continuous_id).comp (continuous_normCEquiv_symm m)

private abbrev labels (m : ℕ) : Pt (fixedSN.KI (unaryRanks m)).hom →* norm m :=
  (normalizerCoord m).toMonoidHom.comp ((compHom (unaryRanks m) ∅).comp (kFst (unaryRanks m)))

private theorem continuous_labels (m : ℕ) : Continuous (labels m) :=
  (continuous_normalizerCoord m).comp
    ((continuous_compHom (unaryRanks m) ∅).comp (continuous_kFst (unaryRanks m)))

private abbrev normalizerPower (m q : ℕ) : norm m →* norm m :=
  normalizerMap (adamsTop q)

private theorem continuous_normalizerPower (m q : ℕ) : Continuous (normalizerPower m q) :=
  continuous_normalizerMap _ (continuous_pow q)

/-- The projection to the actual analytic normalizer labels on the unary
zero-support simplicial space. -/
def analyticZeroTopToNormalizer (m : ℕ) :
    topDiag (anAct (unaryRanks m) ∅) ⟶ topDiag (trivTopAct (norm m)) :=
  (forgetCoord (anAct (unaryRanks m) ∅)).topDiagHom ≫
    (homCoord (labels m) (continuous_labels m)).topDiagHom

/-- The analytical rigid Adams map intertwines the actual power strictly on these labels. -/
theorem psiAnTop_zeroToNormalizer (m q : ℕ) (hq : 0 < q) :
    psiAnTop q hq (unaryRanks m) ∅ ≫ analyticZeroTopToNormalizer m =
      analyticZeroTopToNormalizer m ≫
        (homCoord (normalizerPower m q) (continuous_normalizerPower m q)).topDiagHom := by
  refine NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun y => ?_)
  change (PUnit.unit, fun i => labels m (((psiAnTop q hq (unaryRanks m) ∅).app s y).2 i)) =
    (PUnit.unit, fun i => normalizerPower m q (labels m (y.2 i)))
  exact Prod.ext rfl (funext fun i =>
    congrArg (fun z => z.1 (0 : Fin 1)) (psiAnTop_kcoord q hq (unaryRanks m) ∅ s y i))

private abbrev analyticZeroPiece (m : ℕ) := E0an.obj (rigC PZ CT hRT (unaryRanks m) ∅)

/-- The weak comparison of the actual analytic unary zero-support piece with the
selected bar of the semidirect normalizer. -/
def analyticZeroToNormalizer (m : ℕ) : analyticZeroPiece m ⟶ singBar (norm m) :=
  anEmptyToBG (unaryRanks m) ≫
    diagSingMap (bIso (normalizerCoord m) (continuous_normalizerCoord m)
      (continuous_normalizerCoord_symm m)).hom ≫ inv (bsingHom (norm m))

theorem analyticZeroToNormalizer_weak (m : ℕ) :
    SSetW.IsWeakEquivalence (analyticZeroToNormalizer m) :=
  (weq_anEmptyToBG (unaryRanks m)).comp
    ((SSetW.isWeakEquivalence_of_isIso _).comp (SSetW.isWeakEquivalence_of_isIso _))

private theorem analyticZeroToNormalizer_bsing (m : ℕ) :
    analyticZeroToNormalizer m ≫ bsingHom (norm m) =
      (E0anRigIso (unaryRanks m) ∅).hom ≫
        diagSingMap (anRigTopIso (unaryRanks m) ∅).hom ≫
        diagSingMap (analyticZeroTopToNormalizer m) := by
  have labelsEq :
      (homCoord ((compHom (unaryRanks m) ∅).comp (kFst (unaryRanks m)))
        ((continuous_compHom (unaryRanks m) ∅).comp (continuous_kFst (unaryRanks m)))).topDiagHom ≫
        (bIso (normalizerCoord m) (continuous_normalizerCoord m)
          (continuous_normalizerCoord_symm m)).hom =
      (homCoord (labels m) (continuous_labels m)).topDiagHom :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  have labelMap := congrArg diagSingMap labelsEq
  rw [dsm_comp] at labelMap
  simp only [analyticZeroToNormalizer, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
    anEmptyToBG_label, labelSS_eq, labelTop, analyticZeroTopToNormalizer, dsm_comp]
  rw [labelMap]

/-- The actual analytic section operation is intertwined with the selected
semidirect normalizer power by the specified weak comparison. -/
theorem psiAnZeroToNormalizer (m q : ℕ) (hq : 0 < q) :
    E0an.map (homRCC CT hRT hRT (psiSNHom q hq) (unaryRanks m) ∅) ≫ analyticZeroToNormalizer m =
      analyticZeroToNormalizer m ≫ analyticNormalizerBarPower (m + 1) q := by
  apply (cancel_mono (bsingHom (norm m))).1
  have hBar := bsingHom_natural (normalizerPower m q) (continuous_normalizerPower m q)
  change analyticNormalizerBarPower (m + 1) q ≫ bsingHom (norm m) = _ at hBar
  rw [Category.assoc, Category.assoc, hBar, ← Category.assoc (analyticZeroToNormalizer m),
    analyticZeroToNormalizer_bsing m]
  have sec := congrArg (· ≫ diagSingMap (analyticZeroTopToNormalizer m))
    (psiAnTop_sec q hq (unaryRanks m) ∅)
  simp only [Category.assoc] at sec ⊢
  rw [sec, ← dsm_comp, psiAnTop_zeroToNormalizer, dsm_comp]
  rfl

end StableAdams.ArithmeticFractureSquare.PointNerve
