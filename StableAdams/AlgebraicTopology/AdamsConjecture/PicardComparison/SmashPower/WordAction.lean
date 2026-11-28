module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.PermutationWord
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Tuple
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSectionProjection
import StableAdams.CategoryTheory.Monoidal.Permutative.ShuffleArrowFunctor
import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.RealizedMultiplication
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.PermCat
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable (X : PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

def smallOriginalValue (n : ℕ) (x : RV X n) : smallValue X n := by
  cases n with
  | zero => exact true
  | succ n => exact smallPowerTensorHomeo X n x

private def smallOriginalPair (x : GV X) : Σ n, smallValue X n := ⟨x.1, smallOriginalValue X x.1 x.2⟩

theorem smallOriginalValue_mul (i j : ℕ) (a : RV X i) (b : RV X j) :
    nativePowerProduct (smallPointed X) (smallOriginalValue X i a) (smallOriginalValue X j b) =
      smallOriginalValue X (i + j) (tV X a b) := by
  cases i with
  | zero =>
    exact castN_of_sig (congrArg (smallOriginalPair X) (tV_unit_left j a b)).symm
      (Nat.zero_add j).symm
  | succ i =>
    cases j with
    | zero =>
      exact castN_of_sig (congrArg (smallOriginalPair X) (tV_unit_right (i + 1) a b)).symm rfl
    | succ j => exact (smallPowerTensorHomeo_mul X i j a b).symm

theorem smallOriginalValue_act (n : ℕ) (f : SM X n) (x : RV X n) :
    nativeSmallLabelAct X n f (smallOriginalValue X n x) = smallOriginalValue X n (sv f x) := by
  cases n with
  | zero => rfl
  | succ n =>
    let e := smallPowerTensorHomeo X n
    change e (sv f (e.symm (e x))) = e (sv f x)
    rw [Homeomorph.symm_apply_apply]

variable {ι : Type}

theorem smallOriginalValue_fold (rank : ι → ℕ) (v : ∀ i, RV X (rank i)) (l : List ι) :
    packedPowerValue (smallPointed X) rank (fun i ↦ smallOriginalValue X (rank i) (v i)) true l =
      smallOriginalValue X (l.map rank).sum (gradedValueFold (selfEqFixedSmash X) rank v l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change nativePowerProduct (smallPointed X) (smallOriginalValue X (rank i) (v i))
      (packedPowerValue (smallPointed X) rank (fun i ↦ smallOriginalValue X (rank i) (v i)) true l) =
      smallOriginalValue X (rank i + (l.map rank).sum) _
    rw [ih]
    exact smallOriginalValue_mul X (rank i) (l.map rank).sum (v i) _

set_option maxHeartbeats 650000 in
theorem nativeWordLabel_packed (rank : ι → ℕ) (v : ∀ i, RV X (rank i))
    (a : ι → (selfEqDiscreteFixedSmash X).Obj) (ha : ∀ i, (selfEqDiscreteFixedSmash X).grade (a i) = rank i)
    (w : List ℕ) (l : List ι)
    (h : (selfEqDiscreteFixedSmash X).morGrade
      (wordVal (P := (selfEqDiscreteFixedSmash X).toPermCat) a w l) = (l.map rank).sum) :
    let x := fun i ↦ smallOriginalValue X (rank i) (v i)
    let f : SM X (l.map rank).sum := (selfEqDiscreteFixedSmash X).labelAt _ h
    (⟨(l.map rank).sum, nativeSmallLabelAct X _ f
      (packedPowerValue (smallPointed X) rank x true l)⟩ : Σ n, smallValue X n) =
      ⟨((act w l).map rank).sum, packedPowerValue (smallPointed X) rank x true (act w l)⟩ := by
  intro x f
  let sec := StableAdams.ConnectiveComplexKTheory.MayGamma.selfEqSec X
  let b := fun i ↦ sec.obMap (a i)
  have hb : ∀ i, (selfEqFixedSmash X).grade (b i) = rank i := fun i ↦
    (sec.grade_obMap (a i)).trans (ha i)
  have hw : sec.morMap (wordVal a w l) = wordVal b w l :=
    strictPerm_wordVal sec.toStrict a w l
  have hm := (sec.morGrade_morMap (wordVal a w l)).trans h
  have hb' : (selfEqFixedSmash X).morGrade (wordVal b w l) = (l.map rank).sum :=
    (congrArg (selfEqFixedSmash X).morGrade hw.symm).trans hm
  have hl : (selfEqFixedSmash X).labelAt (wordVal b w l) hb' = f :=
    ((selfEqFixedSmash X).labelAt_congr hw hm hb').symm.trans
      (sec.labelAt_morMap _ hm h)
  have he := congrArg (smallOriginalPair X)
    (wordLabel_action_read (selfEqFixedSmash X) rank v b hb w l hb')
  rw [smallOriginalValue_fold, smallOriginalValue_fold]
  let n := (l.map rank).sum
  let t := gradedValueFold (selfEqFixedSmash X) rank v l
  have ht := smallOriginalValue_act X n f t
  refine (congrArg (fun z : smallValue X n ↦ (⟨n, z⟩ : Σ k, smallValue X k)) ht).trans ?_
  have he' : (⟨n, smallOriginalValue X n (sv ((selfEqFixedSmash X).labelAt (wordVal b w l) hb') t)⟩ :
      Σ k, smallValue X k) =
    ⟨((act w l).map rank).sum,
      smallOriginalValue X ((act w l).map rank).sum (gradedValueFold (selfEqFixedSmash X) rank v (act w l))⟩ := he
  exact (congrArg (fun g : SM X n ↦ (⟨n, smallOriginalValue X n (sv g t)⟩ : Σ k, smallValue X k))
    hl.symm).trans he'

end StableAdams.EvenPicardSpectrum.MayRectification
