module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Pairing
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanLoopEvaluation
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

local notation "powSmash" => StableAdams.SectionedFibrationClassification.SmashPow.smash
local notation "powQuot" => StableAdams.SectionedFibrationClassification.SmashPow.quot₂

private def powSmashCompare (A B : PtSSet.{0}) : smash A B ⟶ powSmash A B where
  app U := PointedSmash.lift (fun a b ↦ powQuot A B (a, b))
    (fun b ↦ by
      change powQuot A B ((A.obj U).point, b) = none
      unfold StableAdams.SectionedFibrationClassification.SmashPow.quot₂
      rw [dite_eq_right (fun h ↦ h.1 rfl)])
    (fun a ↦ by
      change powQuot A B (a, (B.obj U).point) = none
      unfold StableAdams.SectionedFibrationClassification.SmashPow.quot₂
      rw [dite_eq_right (fun h ↦ h.2 rfl)])
  naturality U V θ := PointedSmash.hom_ext fun a b ↦ by
    exact app_naturality_toFun (StableAdams.SectionedFibrationClassification.SmashPow.smashQuot A B) θ (a, b)

private theorem powSmashCompare_bijective (A B : PtSSet.{0}) (U : SimplexCategoryᵒᵖ) :
    Function.Bijective ((powSmashCompare A B).app U).toFun := by
  classical
  let f := ((powSmashCompare A B).app U).toFun
  let g : (powSmash A B).obj U → (smash A B).obj U :=
    fun o ↦ o.elim (PointedSmash.mk (A.obj U).point (B.obj U).point)
      (fun p ↦ PointedSmash.mk p.1.1 p.1.2)
  have hleft : Function.LeftInverse g f := by
    intro z
    obtain ⟨a, b, rfl⟩ := PointedSmash.mk_surjective z
    change g (powQuot A B (a,b)) = PointedSmash.mk a b
    by_cases h : a ≠ (A.obj U).point ∧ b ≠ (B.obj U).point
    · rw [StableAdams.SectionedFibrationClassification.SmashPow.quot₂, dite_eq_left h]
      rfl
    · rw [StableAdams.SectionedFibrationClassification.SmashPow.quot₂, dite_eq_right h]
      push Not at h
      by_cases ha : a = (A.obj U).point
      · rw [ha, PointedSmash.mk_point_left]
        rfl
      · have hb := h ha
        rw [hb, PointedSmash.mk_point_right]
        rfl
  have hright : Function.RightInverse g f := by
    intro z
    cases z with
    | none =>
      change powQuot A B ((A.obj U).point, (B.obj U).point) = none
      rw [StableAdams.SectionedFibrationClassification.SmashPow.quot₂, dite_eq_right (fun h ↦ h.1 rfl)]
    | some z =>
      change powQuot A B z.1 = some z
      rw [StableAdams.SectionedFibrationClassification.SmashPow.quot₂, dite_eq_left z.2]
  exact ⟨hleft.injective, hright.surjective⟩

private instance (A B : PtSSet.{0}) : IsIso (toSSet.map (powSmashCompare A B)) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun U ↦
    (isIso_iff_bijective _).2 (powSmashCompare_bijective A B U)

local notation "FX" => StableAdams.SectionedFibrationClassification.SmashPow.FX
local notation "FinU" => StableAdams.SectionedFibrationClassification.SmashPow.FinU

private def positiveBlock (Y : PtSSet.{0}) (i j : ℕ) :
    powSmash (FX Y (i + 1)) (FX Y (j + 1)) ≅ FX Y (i + 1 + (j + 1)) :=
  StableAdams.SectionedFibrationClassification.SmashPow.concatIso Y (FinU (i + 1)) (FinU (j + 1)) ≪≫
    StableAdams.SectionedFibrationClassification.SmashPow.powIso Y (StableAdams.SectionedFibrationClassification.SmashPow.blockEquiv (i + 1) (j + 1))

private def positiveFold (Y : PtSSet.{0}) (i j : ℕ) :
    smash (FX Y (i + 1)) (FX Y (j + 1)) ⟶ FX Y (i + 1 + (j + 1)) :=
  powSmashCompare _ _ ≫ (positiveBlock Y i j).hom

private theorem positiveFold_weak (Y : PtSSet.{0}) (i j : ℕ) :
    SSetW.IsWeakEquivalence (toSSet.map (positiveFold Y i j)) := by
  rw [positiveFold, toSSet.map_comp]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (SSetW.isWeakEquivalence_of_isIso _)

private theorem positiveFold_app (Y : PtSSet.{0}) (i j : ℕ) (U : SimplexCategoryᵒᵖ)
    (x : (FX Y (i + 1)).obj U) (y : (FX Y (j + 1)).obj U) :
    ((positiveFold Y i j).app U).toFun (PointedSmash.mk x y) = mul (X := Y) x y := rfl

private def mayRealUnit (Y : PtSSet.{0}) (n : ℕ) :
    FX Y n ⟶ PtTop.sing (mayRealPower Y n) :=
  StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.unitK (FX Y n)

private theorem mayRealUnit_weak (Y : PtSSet.{0}) (n : ℕ) :
    SSetW.IsWeakEquivalence (toSSet.map (mayRealUnit Y n)) :=
  KanQuillen.isWeakEquivalence_unit _

set_option backward.isDefEq.respectTransparency false in
private theorem positiveFold_unit (Y : PtSSet.{0}) (i j : ℕ) :
    smashMap (mayRealUnit Y (i + 1)) (mayRealUnit Y (j + 1)) ≫
        maySingularTensor Y (Nat.zero_lt_succ i) (Nat.zero_lt_succ j) =
      positiveFold Y i j ≫ mayRealUnit Y (i + 1 + (j + 1)) := by
  apply NatTrans.ext
  funext U
  obtain ⟨⟨n⟩⟩ := U
  apply PointedSmash.hom_ext
  intro x y
  let A := mayRealPower Y (i + 1 + (j + 1))
  apply (A.X.toSSetObjEquivSet (op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro t
  change A.X.toSSetObjEquivSet _ (maySingularTensorValue Y _
      (((mayRealUnit Y (i + 1)).app _).toFun x)
      (((mayRealUnit Y (j + 1)).app _).toFun y)) t =
    simplex (((positiveFold Y i j).app _).toFun (PointedSmash.mk x y)) t
  rw [maySingularTensorValue_read, positiveFold_app]
  exact tV_simplex (X := Y) (i := i + 1) (j := j + 1) (n := n) x y t

theorem maySingularTensor_weak (Y : PtSSet.{0}) (i j : ℕ) :
    SSetW.IsWeakEquivalence
      (toSSet.map (maySingularTensor Y (Nat.zero_lt_succ i) (Nat.zero_lt_succ j))) := by
  let u := mayRealUnit Y (i + 1)
  let v := mayRealUnit Y (j + 1)
  have e : smashMap u v =
      smashMap u (𝟙 _) ≫ smashMap (𝟙 _) v :=
    NatTrans.ext (funext fun _ ↦ PointedSmash.hom_ext fun _ _ ↦ rfl)
  have h : SSetW.IsWeakEquivalence (toSSet.map (smashMap u v)) := by
    rw [e, toSSet.map_comp]
    exact (StableAdams.SectionedFibrationClassification.Bilinear.smashMap_left_weak _ _ (mayRealUnit_weak Y (i + 1))).comp
      (StableAdams.SectionedFibrationClassification.Bilinear.smashMap_right_weak _ _ (mayRealUnit_weak Y (j + 1)))
  apply SSetW.IsWeakEquivalence.of_comp_right h
  rw [← toSSet.map_comp, positiveFold_unit, toSSet.map_comp]
  exact (positiveFold_weak Y i j).comp (mayRealUnit_weak Y _)

end StableAdams.EvenPicardSpectrum.MayRectification
