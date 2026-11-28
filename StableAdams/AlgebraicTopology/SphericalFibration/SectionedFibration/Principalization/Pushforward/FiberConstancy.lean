module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.BlockMap
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.NaturalTransformationSpace
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.BlockReset
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedSmashFibration StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh

noncomputable section
universe u v
namespace StableAdams.BlockQuotientDescent

theorem finite_product_constancy {ι : Type} [Fintype ι]
    {A : ι → Type u} {B : ι → Type v} {C : Type*}
    (q : ∀ i, A i → B i) (f : (∀ i, A i) → C)
    (hf : ∀ (i : ι) (x y : ∀ i, A i), (∀ j, j ≠ i → x j = y j) →
      q i (x i) = q i (y i) → f x = f y)
    (x y : ∀ i, A i) (h : ∀ i, q i (x i) = q i (y i)) : f x = f y := by
  classical
  have aux : ∀ (s : Finset ι) (x y : ∀ i, A i),
      (∀ i, i ∉ s → x i = y i) → (∀ i, q i (x i) = q i (y i)) → f x = f y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x y he _
      exact congrArg f (funext fun i ↦ he i (by simp))
    | @insert i s hi ih =>
      intro x y he hq
      let z := Function.update x i (y i)
      have hxz : f x = f z := hf i x z
        (fun j hj ↦ by simp only [z, Function.update_of_ne hj])
        (by simpa only [z, Function.update_self] using hq i)
      refine hxz.trans (ih z y ?_ ?_)
      · intro j hj
        by_cases hji : j = i
        · subst j; simp only [z, Function.update_self]
        · simpa only [z, Function.update_of_ne hji] using he j
            (by simp only [Finset.mem_insert, not_or]; exact ⟨hji, hj⟩)
      · intro j
        by_cases hji : j = i
        · subst j; simp only [z, Function.update_self]
        · simpa only [z, Function.update_of_ne hji] using hq j
  exact aux Finset.univ x y (fun i hi ↦ (hi (Finset.mem_univ i)).elim) h

theorem blockQuotient_eq_cases (X : SmashPow.PtSSet.{u}) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (s : Fin (n + 1)) (hs : s ≠ 0)
    (x y : Fobj (factors X I) (blockSubset d.toFun s))
    (h : blockQuotient d.toFun I.val s d.map_zero hs X x =
      blockQuotient d.toFun I.val s d.map_zero hs X y) :
    x = y ∨
      ((∃ j : BlockPos d.toFun I.val s,
          coord (factors X I) x j.val = (factors X I).y₀ j.val.val) ∧
       (∃ j : BlockPos d.toFun I.val s,
          coord (factors X I) y j.val = (factors X I).y₀ j.val.val)) := by
  by_cases hp : 0 < ∑ a ∈ Finset.univ.filter (fun a ↦ d.toFun a = s), I.val a
  · rw [blockQuotient_positive d.toFun I.val s d.map_zero hs X hp] at h
    letI : Nonempty (BlockPos d.toFun I.val s) := blockPos_nonempty d.toFun I.val s d.map_zero hs hp
    have hf : Flat.mk (F := rankFamily X (fun j : BlockPos d.toFun I.val s ↦ I.val j.val.val.succ))
        (fun j ↦ coord (factors X I) x j.val) =
      Flat.mk (F := rankFamily X (fun j : BlockPos d.toFun I.val s ↦ I.val j.val.val.succ))
        (fun j ↦ coord (factors X I) y j.val) := by
      apply (finiteOrderedHomeo X (fun j : BlockPos d.toFun I.val s ↦ I.val j.val.val.succ)
        (blockPos_grade_pos d.toFun I.val s)).injective
      apply (GradeTree.rankCast X (blockPos_grade_sum d.toFun I.val s d.map_zero hs)).injective
      have hx := congrArg (GradeTree.rankCast X
        (blockPos_grade_sum d.toFun I.val s d.map_zero hs))
        (finiteOrderedHomeo_mk X (fun j : BlockPos d.toFun I.val s ↦ I.val j.val.val.succ)
          (blockPos_grade_pos d.toFun I.val s) (fun j ↦ coord (factors X I) x j.val))
      have hy := congrArg (GradeTree.rankCast X
        (blockPos_grade_sum d.toFun I.val s d.map_zero hs))
        (finiteOrderedHomeo_mk X (fun j : BlockPos d.toFun I.val s ↦ I.val j.val.val.succ)
          (blockPos_grade_pos d.toFun I.val s) (fun j ↦ coord (factors X I) y j.val))
      exact hx.trans (h.trans hy.symm)
    rcases (Flat.mk_eq_iff _ _).mp hf with hxy | hfat
    · left
      exact (positiveCoordinates (blockSubset d.toFun s) (blockPositive d.toFun I.val s)
        (factors X I) (block_zero_factor d.toFun I.val s X)).injective hxy
    · exact Or.inr hfat
  · left
    have hz : (∑ a ∈ Finset.univ.filter (fun a ↦ d.toFun a = s), I.val a) = 0 :=
      Nat.eq_zero_of_not_pos hp
    funext j
    have hdj : d.toFun j.val.succ = s := by
      rcases mem_pointedFibre.mp j.property with hj | hj
      · exact (Fin.succ_ne_zero _ hj).elim
      · exact hj
    have hzj : I.val j.val.succ = 0 :=
      (Finset.sum_eq_zero_iff.mp hz) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj⟩)
    exact @Subsingleton.elim _ (realizedFactors_zero X (fun i ↦ I.val i.succ) j.val hzj) _ _

theorem blockSourceIndex_image {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (S : RS n) (s : Crd S) (j : Crd (blockSubset d.toFun s.val.succ)) :
    d.toFun (blockSourceIndex d S s j).val.succ = s.val.succ := by
  rcases mem_pointedFibre.mp j.property with h | h
  · exact (Fin.succ_ne_zero _ h).elim
  · exact h

theorem blockGrouping_symm_coord {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (S : RS n) (Y : CWFactors.{u} m)
    (z : StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ s : Crd S, Fobj Y (blockSubset d.toFun s.val.succ)))
    (s : Crd S) (j : Crd (blockSubset d.toFun s.val.succ)) :
    coord Y ((blockGrouping d S Y).symm z) (blockSourceIndex d S s j) =
      coord Y (z s) j :=
  congrFun (congrFun ((blockGrouping d S Y).apply_symm_apply z) s) j

theorem resetBlock_grouping_eq {m n : ℕ} (X : SmashPow.PtSSet.{u})
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (S : RS n) (s : Crd S)
    (z w : StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ t : Crd S, Fobj (factors X I) (blockSubset d.toFun t.val.succ)))
    (h : ∀ t, t ≠ s → z t = w t) :
    resetBlock X d I s.val.succ (Fin.succ_ne_zero _) (sourceSupport d S)
        ((blockGrouping d S (factors X I)).symm z) =
      resetBlock X d I s.val.succ (Fin.succ_ne_zero _) (sourceSupport d S)
        ((blockGrouping d S (factors X I)).symm w) := by
  funext j
  change coord (factors X I) _ j = coord (factors X I) _ j
  rw [coord_resetBlock, coord_resetBlock]
  split_ifs with hj
  · rfl
  · have ht : sourceBlockIndex d S j ≠ s := by
      intro he
      apply hj
      have hh := congrArg (fun t : Crd S ↦ t.val.succ) he
      simpa only [sourceBlockIndex, Fin.succ_pred] using hh
    change coord (factors X I) (z (sourceBlockIndex d S j)) (sourceBlockInput d S j) =
      coord (factors X I) (w (sourceBlockIndex d S j)) (sourceBlockInput d S j)
    rw [h _ ht]

theorem structural_grouping_oneblock {G : GradedGamma.{u}} (A : RigS G)
    (X : SmashPow.PtSSet.{u}) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (S : RS n) (s : Crd S)
    (p : NE (factors X I) (sections A m I))
    (z w : StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ t : Crd S, Fobj (factors X I) (blockSubset d.toFun t.val.succ)))
    (hout : ∀ t, t ≠ s → z t = w t)
    (hq : blockOutput X d I S s (z s) = blockOutput X d I S s (w s)) :
    structural A d I (sourceSupport d S) S (image_sourceSupport_le d I S)
        ((nat p).val (sourceSupport d S) ((blockGrouping d S (factors X I)).symm z)) =
      structural A d I (sourceSupport d S) S (image_sourceSupport_le d I S)
        ((nat p).val (sourceSupport d S) ((blockGrouping d S (factors X I)).symm w)) := by
  have hb := (GradeTree.rankCast X
    (MonoidGamma.push_apply_ne d I (Fin.succ_ne_zero s.val)).symm).injective hq
  rcases blockQuotient_eq_cases X d I s.val.succ (Fin.succ_ne_zero _) (z s) (w s) hb with he | ⟨hz, hw⟩
  · have hzw : z = w := by
      funext t
      by_cases ht : t = s
      · subst t; exact he
      · exact hout t ht
    rw [hzw]
  · obtain ⟨j, hj⟩ := hz
    obtain ⟨k, hk⟩ := hw
    have hx := positive_block_reset A X d I (sourceSupport d S) S
      (image_sourceSupport_le d I S) s.val.succ (Fin.succ_ne_zero _)
      (blockSourceIndex d S s j.val) (blockSourceIndex_image d S s j.val)
      (blockPos_grade_pos d.toFun I.val s.val.succ j) p
      ((blockGrouping d S (factors X I)).symm z)
      ((blockGrouping_symm_coord d S (factors X I) z s j.val).trans hj)
    have hy := positive_block_reset A X d I (sourceSupport d S) S
      (image_sourceSupport_le d I S) s.val.succ (Fin.succ_ne_zero _)
      (blockSourceIndex d S s k.val) (blockSourceIndex_image d S s k.val)
      (blockPos_grade_pos d.toFun I.val s.val.succ k) p
      ((blockGrouping d S (factors X I)).symm w)
      ((blockGrouping_symm_coord d S (factors X I) w s k.val).trans hk)
    exact hx.symm.trans ((congrArg
      (fun v ↦ structural A d I (sourceSupport d S) S (image_sourceSupport_le d I S)
        ((nat p).val (sourceSupport d S) v))
      (resetBlock_grouping_eq X d I S s z w hout)).trans hy)

theorem structural_blockMap_constancy {G : GradedGamma.{u}} (A : RigS G)
    (X : SmashPow.PtSSet.{u}) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (S : RS n) (p : NE (factors X I) (sections A m I))
    (x y : Fobj (factors X I) (sourceSupport d S))
    (h : blockMap X d I S x = blockMap X d I S y) :
    structural A d I (sourceSupport d S) S (image_sourceSupport_le d I S)
        ((nat p).val (sourceSupport d S) x) =
      structural A d I (sourceSupport d S) S (image_sourceSupport_le d I S)
        ((nat p).val (sourceSupport d S) y) := by
  let e := blockGrouping d S (factors X I)
  have he := finite_product_constancy
    (fun s : Crd S ↦ blockOutput X d I S s)
    (fun z ↦ structural A d I (sourceSupport d S) S (image_sourceSupport_le d I S)
      ((nat p).val (sourceSupport d S) (e.symm z)))
    (fun s z w ho hq ↦ structural_grouping_oneblock A X d I S s p z w ho hq)
    (e x) (e y) (fun s ↦ congrFun h s)
  simpa only [Homeomorph.symm_apply_apply] using he

end StableAdams.BlockQuotientDescent
