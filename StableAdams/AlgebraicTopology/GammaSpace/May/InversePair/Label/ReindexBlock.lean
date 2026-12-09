module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.BlockSum
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.BlockFormula
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.BlockSumMul

@[expose] public section

open CategoryTheory
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.SectionedFibrationClassification.Shuffle

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable {P : FixedSmashData.{u}} {A B : Type} [DecidableEq A] [LinearOrder A] [Fintype A]
  [DecidableEq B] [LinearOrder B] [Fintype B]
  {a₀ : A} {b₀ : B} {I : NatGrade A a₀} {J : NatGrade B b₀}

omit [LinearOrder B] [Fintype B] in
theorem orderedLabel_blockLab (d : A → B) (a : FwdOb P I) (l : List {s : B // s ≠ b₀}) :
    orderedLabel (fun s ↦ LabT a (blk d b₀ s)) l = blockLab d a l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    exact congrArg (P.tM _ _ (LabT a (blk d b₀ s))) ih

theorem label_after_sort {M : Type*} [Monoid M] (La Li Ld Ldi B Bi s V H G : M)
    (ha : La * Li = 1) (hd : Ldi * Ld = 1) (hB : Bi * B = 1) (h : La = Ld * (B * s)) :
    s * (Li * ((Ld * (V * H)) * G)) = Bi * (V * (H * G)) := by
  have hc : s * (Li * Ld) = Bi := by
    calc
      s * (Li * Ld) = (Bi * B) * (s * (Li * Ld)) := by rw [hB, one_mul]
      _ = Bi * (B * s * (Li * Ld)) := by simp only [mul_assoc]
      _ = _ := by
        have hunit : B * s * (Li * Ld) = 1 := by
          have hconj : Ld * (B * s * (Li * Ld)) = Ld := by
            calc
              _ = (La * Li) * Ld := by rw [h]; simp only [mul_assoc]
              _ = _ := by rw [ha, one_mul]
          have he := congrArg (Ldi * ·) hconj
          rw [← mul_assoc, hd, one_mul] at he
          exact he
        rw [hunit, mul_one]
  simpa only [mul_assoc] using congrArg (· * (V * (H * G))) hc

set_option maxHeartbeats 1000000 in
theorem nativeLabel_block_readout (d : A → B) (h : NatGrade.push d b₀ I = J)
    (a : FwdOb P I) (S : RigidSubset B b₀) (f : FwdMor P J)
    (hf : f.srcOb = reindexOb' d b₀ h a) (g : P.M (mu J S))
    (e₁ : mu J S = mu I (pullback d b₀ S))
    (e₂ : (((ordList S).map fun s ↦ mu I (blk (a₀ := a₀) d b₀ s)).sum) =
      mu I (pullback d b₀ S))
    (e₃ : P.grade (tensorFam (ptFam (P := P) I) (flat (a₀ := a₀) d b₀ (ordList S))) =
      mu I (pullback d b₀ S)) :
    mcast e₃ (sortLab d S) *
      (InvLabT a (pullback d b₀ S) * mcast e₁ (f.compLabel S * g)) =
    mcast e₂ (orderedLabel (fun s ↦ InvLabT a (blk d b₀ s)) (ordList S)) *
      (mcast e₁ (mcast (mu_ordList S).symm (Gt (outCoord f).1 (ordList S))) *
        (mcast e₁ (InvLabT f.tgtOb S) * mcast e₁ g)) := by
  let Ld := mcast e₁ (LabT f.srcOb S)
  let Ldi := mcast e₁ (InvLabT f.srcOb S)
  let B := mcast e₂ (blockLab d a (ordList S))
  let Bi := mcast e₂ (orderedLabel (fun s ↦ InvLabT a (blk d b₀ s)) (ordList S))
  let s := mcast e₃ (sortLab d S)
  have ha := (LabT_mul_InvLabT a (pullback d b₀ S)).1
  have hd : Ldi * Ld = 1 := by
    exact (mcast_mul e₁ _ _).symm.trans
      ((congrArg (mcast e₁) (LabT_mul_InvLabT f.srcOb S).2).trans (mcast_one e₁))
  have hB : Bi * B = 1 := by
    change mcast e₂ _ * mcast e₂ _ = _
    rw [← mcast_mul, ← orderedLabel_blockLab]
    rw [orderedLabel_inverse _ _ (fun s ↦ (LabT_mul_InvLabT a (blk d b₀ s)).2),
      mcast_one]
  have hLa : LabT a (pullback d b₀ S) = Ld * (B * s) := by
    rw [show Ld = mcast e₁ (LabT (reindexOb' d b₀ h a) S) from congrArg (fun b ↦ mcast e₁ (LabT b S)) hf]
    exact LabT_pullback d h a S e₁ e₂ e₃
  rw [compLabel_eq, mcast_mul, mcast_mul, mcast_mul]
  exact label_after_sort _ _ Ld Ldi B Bi s _ _ _ ha hd hB hLa

end StableAdams.EvenPicardSpectrum.MayRectification
