module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.SubdivisionLoop
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.StabilizationHom
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.PairingWeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.Naturality
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.PointAction
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal StableAdams.SmashingLocalization.symSimplicial CategoryTheory.eHomEquiv

open CategoryTheory MonoidalCategory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

private abbrev A (n : ℕ) := PtTop.sing (commonRealPointed X n)
private abbrev L {n : ℕ} (f : SM X (n+1)) := PtTop.singMap (nativeConstantLabelAtPoint X f)
private abbrev μ (i j : ℕ) : smash (A X i) (A X j) ⟶ A X (i+1+j) := maySingularTensor (smallPointed X) (Nat.zero_lt_succ i) (Nat.zero_lt_succ j)

private theorem readLabel {i : ℕ} (f : SM X (i+1)) (U : SimplexCategoryᵒᵖ)
    (x : (A X i).obj U) (t : simplexParameter U.unop.len) :
    (commonRealPointed X i).X.toSSetObjEquivSet U (((L X f).app U).toFun x) t =
      nativeSmallLabelAct X _ f ((commonRealPointed X i).X.toSSetObjEquivSet U x t) := by
  change (nativeConstantLabelAtPoint X f).f _ = _
  exact nativeConstantLabelAtPoint_read X f _

theorem nativePositiveSingularTensor_label_square {i j : ℕ} (f : SM X (i+1)) (g : SM X (j+1)) :
    smashMap (L X f) (L X g) ≫ μ X i j = μ X i j ≫ L X (tMs X (i+1) (j+1) f g) := by
  apply NatTrans.ext
  funext U
  apply PointedSmash.hom_ext
  intro x y
  apply ((commonRealPointed X (i+1+j)).X.toSSetObjEquivSet U).injective
  apply ContinuousMap.ext
  intro t
  change (mayRealPower (smallPointed X) _).X.toSSetObjEquivSet U
    (maySingularTensorValue (i := i+1) (j := j+1) (smallPointed X) U (((L X f).app U).toFun x) (((L X g).app U).toFun y)) t =
    (commonRealPointed X _).X.toSSetObjEquivSet U
      (((L X (tMs X (i+1) (j+1) f g)).app U).toFun (maySingularTensorValue (i := i+1) (j := j+1) (smallPointed X) U x y)) t
  let Y := smallPointed X
  let H := tMs X (i+1) (j+1) f g
  refine (maySingularTensorValue_read (i := i+1) (j := j+1) Y U _ _ t).trans ?_
  refine (congrArg₂ (tV Y (i := i+1) (j := j+1)) (readLabel X f U x t) (readLabel X g U y t)).trans ?_
  refine (nativeSmallLabelAct_tensor_pos X i j f g _ _).symm.trans ?_
  exact (congrArg (nativeSmallLabelAct X _ H)
    (maySingularTensorValue_read (i := i+1) (j := j+1) Y U x y t).symm).trans
      (readLabel X H U _ t).symm

def nativePositiveSuspendedTensorChart (i j : ℕ) :=
  (asCofSpectrumSmash (A X i) (A X j)).hom ≫ asCofSpectrumMap (μ X i j)

private theorem suspend_comp {A B C : PtSSet.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    asCofSpectrumMap (f ≫ g) = asCofSpectrumMap f ≫ asCofSpectrumMap g := by
  unfold asCofSpectrumMap
  rw [Functor.map_comp, Functor.map_comp]

theorem nativePositiveSuspendedLabel_tensor_square {i j : ℕ} (f : SM X (i+1)) (g : SM X (j+1)) :
    (nativePositiveSuspendedLabel X f ⊗ₘ nativePositiveSuspendedLabel X g) ≫
      nativePositiveSuspendedTensorChart X i j =
    nativePositiveSuspendedTensorChart X i j ≫ nativePositiveSuspendedLabel X (tMs X (i+1) (j+1) f g) := by
  let h := asCofSpectrumSmash_natural (L X f) (L X g)
  let v := μ X i j
  let t := (asCofSpectrumSmash (A X i) (A X j)).hom
  let k := L X (tMs X (i+1) (j+1) f g)
  have hv : asCofSpectrumMap (smashMap (L X f) (L X g)) ≫ asCofSpectrumMap v =
      asCofSpectrumMap v ≫ asCofSpectrumMap k :=
    (suspend_comp _ _).symm.trans ((congrArg asCofSpectrumMap
      (nativePositiveSingularTensor_label_square X f g)).trans (suspend_comp _ _))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ asCofSpectrumMap v) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) hv).trans (Category.assoc _ _ _).symm)))

theorem nativePositiveSuspendedTensorChart_isIso (p i j : ℕ) :
    IsIso ((nativeQLoc p).map (nativePositiveSuspendedTensorChart X i j)) :=
  Localization.inverts (nativeQLoc p) (WCW (WJp p)) _
    ((WCW (WJp p)).comp_mem _ _ (WCW_iso _ _ (Iso.isIso_hom _))
      (asCofSpectrumMap_WCW p _ (maySingularTensor_weak (smallPointed X) i j)))

theorem nativePositiveSuspendedLabel_appendOne_square {i : ℕ} (f : SM X (i+1)) :
    (nativePositiveSuspendedLabel X f ⊗ₘ nativePositiveSuspendedLabel X (n := 0) 1) ≫
      nativePositiveSuspendedTensorChart X i 0 = nativePositiveSuspendedTensorChart X i 0 ≫
      nativePositiveSuspendedLabel X (selfEqTensorOneHom X (i+1) f) :=
  nativePositiveSuspendedLabel_tensor_square X f (1 : SM X 1)

end StableAdams.EvenPicardSpectrum.MayRectification
