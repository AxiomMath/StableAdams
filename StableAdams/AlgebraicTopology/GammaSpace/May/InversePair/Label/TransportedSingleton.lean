module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.BlockSum
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.Transported
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.IteratedComparisonReindex
import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.BlockSumMul
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable {P : FixedSmashData.{u}} {ι : Type}

private theorem mcast_tM {a b c d : ℕ} (h : a = b) (k : c = d)
    (x : P.M a) (y : P.M c) :
    mcast (congrArg₂ Nat.add h k) (P.tM a c x y) = P.tM b d (mcast h x) (mcast k y) := by
  subst b d
  rfl

theorem orderedLabel_cast {r s : ι → ℕ} (h : ∀ i, r i = s i)
    (f : ∀ i, P.M (r i)) (l : List ι) (hl : (l.map r).sum = (l.map s).sum) :
    mcast hl (orderedLabel f l) = orderedLabel (fun i ↦ mcast (h i) (f i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ht : (l.map r).sum = (l.map s).sum :=
      congrArg List.sum (List.map_congr_left fun j _ ↦ h j)
    change mcast (congrArg₂ Nat.add (h i) ht)
      (P.tM _ _ (f i) (orderedLabel f l)) = P.tM _ _ (mcast (h i) (f i)) _
    rw [mcast_tM (h i) ht (f i) (orderedLabel f l), ih ht]

theorem orderedLabel_map {κ : Type} (e : ι → κ) {r : κ → ℕ}
    (f : ∀ j, P.M (r j)) (l : List ι)
    (h : ((l.map e).map r).sum = (l.map (r ∘ e)).sum) :
    mcast h (orderedLabel f (l.map e)) = orderedLabel (fun j ↦ f (e j)) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ht : ((l.map e).map r).sum = (l.map (r ∘ e)).sum :=
      congrArg List.sum List.map_map
    change mcast (congrArg₂ Nat.add rfl ht) (P.tM _ _ (f (e i)) (orderedLabel f (l.map e))) = _
    rw [mcast_tM rfl ht (f (e i)) (orderedLabel f (l.map e)), ih ht] <;> rfl

theorem orderedLabel_map_from {κ : Type} (e : ι → κ) {r : κ → ℕ}
    (f : ∀ j, P.M (r j)) (l : List ι) (l' : List κ) (he : l' = l.map e)
    (h : (l'.map r).sum = (l.map (r ∘ e)).sum) :
    mcast h (orderedLabel f l') = orderedLabel (fun j ↦ f (e j)) l := by
  subst l'
  exact orderedLabel_map e f l h

variable {A B : Type} [DecidableEq A] [LinearOrder A] [Fintype A]
  [DecidableEq B] [LinearOrder B] [Fintype B]
  {a₀ : A} {b₀ : B} {I : NatGrade A a₀} {J : NatGrade B b₀}

theorem transportedLabel_singleton (d : A → B) (h : NatGrade.push d b₀ I = J)
    (a : FwdOb P I) (f : FwdMor P J) (j : {j : B // j ≠ b₀}) :
    let e := mu_pb d b₀ h (single j)
    let k := mu_single' (I := J) j
    mcast k (transportedLabel (blk d b₀ j) (single j) e a f) =
      mcast (e.trans k) (InvLabT a (blk d b₀ j)) * (outCoord f).1 j := by
  intro e k
  have hsmall : (single j).deg ≤ 1 := (deg_single j).le
  have he := transportedLabel_small_target (blk d b₀ j) (single j) e hsmall a f
  have hcomp : mcast k (f.compLabel (single j)) = (outCoord f).1 j :=
    (labelAt_mcast (f.1.cv (single j)) (f.comp_grade (single j)) k (f.single_grade j)).symm
  let L := InvLabT a (blk d b₀ j)
  let K := f.compLabel (single j)
  have h₁ : transportedLabel (blk d b₀ j) (single j) e a f = mcast e L * K := he
  exact (congrArg (mcast k) h₁).trans
    ((mcast_mul k (mcast e L) K).trans (congrArg₂ (· * ·) (mcast_trans e k L) hcomp))

theorem tensor_transportedLabel_singleton (d : A → B) (h : NatGrade.push d b₀ I = J)
    (a : FwdOb P I) (f : FwdMor P J) (l : List {j : B // j ≠ b₀})
    (hl : (l.map (fun j ↦ mu I (blk d b₀ j))).sum = (l.map (fun j : {j : B // j ≠ b₀} ↦ J j)).sum) :
    orderedLabel (P := P)
      (fun j ↦ mcast (mu_single' (I := J) j)
        (transportedLabel (blk d b₀ j) (single j) (mu_pb d b₀ h (single j)) a f)) l =
      mcast hl (orderedLabel (fun j ↦ InvLabT a (blk d b₀ j)) l) * Gt (outCoord f).1 l := by
  have ht : ∀ j : {j : B // j ≠ b₀}, mu I (blk d b₀ j) = J j :=
    fun j ↦ (mu_pb d b₀ h (single j)).trans (mu_single' j)
  have hGt : Gt (outCoord f).1 l = orderedLabel (P := P) (outCoord f).1 l := by
    clear hl
    induction l with
    | nil => rfl
    | cons j l ih => exact congrArg (P.tM (J j) _ ((outCoord f).1 j)) ih
  have he := orderedLabel_cast ht (fun j ↦ InvLabT a (blk d b₀ j)) l hl
  rw [hGt, he, ← orderedLabel_mul]
  exact congrArg (orderedLabel (P := P) · l) (funext (transportedLabel_singleton d h a f))

end StableAdams.EvenPicardSpectrum.MayRectification
