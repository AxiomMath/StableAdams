module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.ArrowFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.PairingWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.RestrictionEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.VertexEvaluation
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem maySingularPowerMul_weak (Y : PtSSet.{0}) (a b : ℕ) :
    SSetW.IsWeakEquivalence (toSSet.map (maySingularPowerMul Y a b)) := by
  cases a with
  | zero =>
    change SSetW.IsWeakEquivalence (toSSet.map
      ((unitorS0 (maySingularPower Y b)).inv ≫
        eqToHom (congrArg (maySingularPower Y) (Nat.zero_add b).symm)))
    exact SSetW.isWeakEquivalence_of_isIso _
  | succ a =>
    cases b with
    | zero =>
      change SSetW.IsWeakEquivalence (toSSet.map
        (smashBraid (maySingularPower Y (a + 1)) ptS0 ≫
          (unitorS0 (maySingularPower Y (a + 1))).inv))
      rw [toSSet.map_comp]
      exact (SSetW.isWeakEquivalence_of_isIso _).comp (SSetW.isWeakEquivalence_of_isIso _)
    | succ b => exact maySingularTensor_weak Y a b

theorem maySingularPowerFold_weak (Y : PtSSet.{0}) (is : List ℕ) :
    SSetW.IsWeakEquivalence (toSSet.map (maySingularPowerFold Y is)) := by
  induction is with
  | nil => exact SSetW.isWeakEquivalence_of_isIso (toSSet.map (𝟙 _))
  | cons i is ih =>
    change SSetW.IsWeakEquivalence (toSSet.map
      (smashMap (𝟙 (maySingularPower Y i)) (maySingularPowerFold Y is) ≫ maySingularPowerMul Y i is.sum))
    rw [toSSet.map_comp]
    exact (StableAdams.SectionedFibrationClassification.Bilinear.smashMap_right_weak _ _ ih).comp
      (maySingularPowerMul_weak Y i is.sum)

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

theorem maySingularPowerOperator_WCW (p : ℕ) {q : ℕ} (is : List ℕ)
    (g : C(simplexParameter q, SM X is.sum)) :
    WCW (WJp p) (maySingularPowerOperator X is g) := by
  unfold maySingularPowerOperator cofibrantOrderedAction
  refine (WCW (WJp p)).comp_mem _ _ (WCW_iso _ _ (by infer_instance)) ?_
  exact asCofSpectrumMap_WCW p _ (nativeOrderedAction_weak_of_fold is g (maySingularPowerFold_weak _ _))

theorem maySingularPowerOperatorOfSimplex_WCW (p : ℕ) {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (is : List ℕ) (g : C(simplexParameter q, SM X is.sum)) :
    WCW (WJp p) (maySingularPowerOperatorOfSimplex X θ is g) :=
  (WCW (WJp p)).comp_mem _ _ (orderedNativeRestriction_WCW p θ _ is)
    (maySingularPowerOperator_WCW X p is _)

theorem mayOperatorBarFiberArrow_WCW (p : ℕ) {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n) :
    WCW (WJp p) (mayOperatorBarFiberArrow X θ s j) := by
  unfold mayOperatorBarFiberArrow
  apply maySingularPowerOperatorOfSimplex_WCW

theorem mayOperatorBarRetaggedArrow_WSD (p : ℕ) {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌) :
    WSD (WCW (WJp p)) (mayOperatorBarRetaggedArrow X θ s) := by
  intro j
  unfold mayOperatorBarRetaggedArrow
  refine (WCW (WJp p)).comp_mem _ _ (WCW_iso _ _ (Iso.isIso_hom _)) ?_
  refine (WCW (WJp p)).comp_mem _ _ (mayOperatorBarFiberArrow_WCW X p θ s j) ?_
  refine (WCW (WJp p)).comp_mem _ _ (WCW_iso _ _ (by infer_instance)) ?_
  exact (WCW (WJp p)).comp_mem _ _ (WCW_iso _ _ (Iso.isIso_inv _))
    (WCW_iso _ _ (Iso.isIso_inv _))

end StableAdams.EvenPicardSpectrum.MayRectification
