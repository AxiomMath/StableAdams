module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.BlockMap
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.FiberConstancy
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedSmashFibration StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
noncomputable section
universe u
namespace StableAdams.BlockQuotientDescent

theorem sourceSupport_mono {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    (sourceSupport d S).carrier ⊆ (sourceSupport d T).carrier := by
  intro a ha
  rcases (sourceSupport_mem d S a).mp ha with rfl | ⟨ha, ha0⟩
  · exact (sourceSupport d T).base_mem
  · exact (sourceSupport_mem d T a).mpr (Or.inr ⟨h ha, ha0⟩)

def sourceSupportMap {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    {S T : RS n} (f : S ⟶ T) : sourceSupport d S ⟶ sourceSupport d T :=
  ⟨(sourceSupport d (suppObj f)).carrier, (sourceSupport d (suppObj f)).base_mem,
    sourceSupport_mono d f.le_src, sourceSupport_mono d f.le_tgt⟩

theorem sourceSupportMap_factor {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    {S T : RS n} (f : S ⟶ T) :
    sourceSupportMap d f =
      (retr (sourceSupport_mono d f.le_src) :
        sourceSupport d S ⟶ sourceSupport d (suppObj f)) ≫
        incl (sourceSupport_mono d f.le_tgt) := by
  apply RigidSubset.hom_ext
  exact (Finset.inter_self _).symm

theorem image_sourceSupport_mem {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (S : RS n) (b : Fin (n + 1)) :
    b ∈ (imageRS d I (sourceSupport d S)).carrier ↔
      b = 0 ∨ (b ∈ S.carrier ∧ b ≠ 0 ∧ ∃ a, d.toFun a = b) := by
  constructor
  · intro hb
    rcases mem_rigidImage.mp hb with rfl | ⟨hb0, ⟨a, ha, hab⟩, hall⟩
    · exact Or.inl rfl
    · right
      refine ⟨?_, hb0, a, hab⟩
      rcases (sourceSupport_mem d S a).mp ha with rfl | ha
      · exact (hb0 (hab.symm.trans d.map_zero)).elim
      · exact hab ▸ ha.1
  · rintro (rfl | ⟨hb, hb0, a, hab⟩)
    · exact base_mem_rigidImage
    · apply mem_rigidImage.mpr
      refine Or.inr ⟨hb0, ⟨a, ?_, hab⟩, ?_⟩
      · exact (sourceSupport_mem d S a).mpr (Or.inr ⟨hab ▸ hb, hab ▸ hb0⟩)
      · intro a' ha'
        exact Or.inl ((sourceSupport_mem d S a').mpr (Or.inr ⟨ha' ▸ hb, ha' ▸ hb0⟩))

theorem image_sourceSupport_supp {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) {S T : RS n} (f : S ⟶ T) :
    (imageRS d I (sourceSupport d (suppObj f))).carrier =
      (imageRS d I (sourceSupport d S)).carrier ∩ f.supp := by
  ext b
  simp only [Finset.mem_inter, image_sourceSupport_mem, suppObj]
  constructor
  · rintro (rfl | ⟨hb, hb0, he⟩)
    · exact ⟨Or.inl rfl, f.base_mem⟩
    · exact ⟨Or.inr ⟨f.le_src hb, hb0, he⟩, hb⟩
  · rintro ⟨he, hb⟩
    rcases he with rfl | ⟨_, hb0, he⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hb, hb0, he⟩

theorem liftTo_sourceSupportMap {G : GradedGamma.{u}} (A : RigS G)
    {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    {S T : RS n} (f : S ⟶ T) :
    (A.sec m I).map (sourceSupportMap d f) ≫
        SectionMaps.liftTo A d I (sourceSupport d T) T (image_sourceSupport_le d I T) =
      SectionMaps.liftTo A d I (sourceSupport d S) S (image_sourceSupport_le d I S) ≫
        (A.sec n (MonoidGamma.push d I)).map f := by
  have hm :
      (retr (rigidImage_mono (sourceSupport_mono d f.le_src)) :
        imageRS d I (sourceSupport d S) ⟶ imageRS d I (sourceSupport d (suppObj f))) ≫
        incl (rigidImage_mono (sourceSupport_mono d f.le_tgt)) ≫
        incl (image_sourceSupport_le d I T) =
      (incl (image_sourceSupport_le d I S) : imageRS d I (sourceSupport d S) ⟶ S) ≫ f := by
    apply RigidSubset.hom_ext
    simp only [comp_supp, incl, retr]
    have hRT : (imageRS d I (sourceSupport d (suppObj f))).carrier ⊆
        (imageRS d I (sourceSupport d T)).carrier :=
      rigidImage_mono (sourceSupport_mono d f.le_tgt)
    rw [Finset.inter_eq_left.mpr hRT, Finset.inter_self]
    exact image_sourceSupport_supp d I f
  rw [sourceSupportMap_factor, Functor.map_comp]
  simp only [SectionMaps.liftTo, Category.assoc]
  rw [← Category.assoc ((A.sec m I).map (incl _)), A.lift_raise,
    Category.assoc, ← Category.assoc ((A.sec m I).map (retr _)), A.lift_lower,
    Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, hm, Functor.map_comp]

theorem structural_sourceSupportMap {G : GradedGamma.{u}} (A : RigS G)
    {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    {S T : RS n} (f : S ⟶ T) (x : (sections A m I).obj (sourceSupport d S)) :
    structural A d I (sourceSupport d T) T (image_sourceSupport_le d I T)
      ((sections A m I).map (sourceSupportMap d f) x) =
      (sections A n (MonoidGamma.push d I)).map f
        (structural A d I (sourceSupport d S) S (image_sourceSupport_le d I S) x) := by
  have h := congrArg (fun g ↦ SSet.toTop.map g) (liftTo_sourceSupportMap A d I f)
  simpa [Functor.map_comp, structural, sections] using
    ConcreteCategory.congr_hom h x

theorem sourceSupportMap_mem {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    {S T : RS n} (f : S ⟶ T) (a : Fin (m + 1)) (ha : a ≠ 0) :
    a ∈ (sourceSupportMap d f).supp ↔ d.toFun a ∈ f.supp ∧ d.toFun a ≠ 0 := by
  change a ∈ (sourceSupport d (suppObj f)).carrier ↔ _
  rw [sourceSupport_mem]
  simp only [ha, false_or, suppObj]

theorem blockQuotient_point (X : SmashPow.PtSSet.{u}) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (s : Fin (n + 1)) (hs : s ≠ 0) :
    blockQuotient d.toFun I.val s d.map_zero hs X
      (ptF (factors X I) (blockSubset d.toFun s)) =
      rpt X (∑ a ∈ Finset.univ.filter (fun a ↦ d.toFun a = s), I.val a) := by
  by_cases hp : 0 < ∑ a ∈ Finset.univ.filter (fun a ↦ d.toFun a = s), I.val a
  · rw [blockQuotient_positive d.toFun I.val s d.map_zero hs X hp]
    letI : Nonempty (BlockPos d.toFun I.val s) :=
      blockPos_nonempty d.toFun I.val s d.map_zero hs hp
    have h := congrArg (GradeTree.rankCast X (blockPos_grade_sum d.toFun I.val s d.map_zero hs))
      (finiteOrderedHomeo_mk X (fun j : BlockPos d.toFun I.val s ↦ I.val j.val.val.succ)
        (blockPos_grade_pos d.toFun I.val s) (fun j ↦ (factors X I).y₀ j.val.val))
    have ht := congrArg (GradeTree.rankCast X (blockPos_grade_sum d.toFun I.val s d.map_zero hs))
      (finiteOrderedHomeo_point X (fun j : BlockPos d.toFun I.val s ↦ I.val j.val.val.succ)
        (blockPos_grade_pos d.toFun I.val s))
    exact h.symm.trans (ht.trans (GradeTree.rankCast_point X _))
  · exact dite_eq_right hp

theorem blockMap_natural (X : SmashPow.PtSSet.{u}) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) {S T : RS n} (f : S ⟶ T)
    (x : Fobj (factors X I) (sourceSupport d S)) :
    blockMap X d I T (Fmap (factors X I) (sourceSupportMap d f) x) =
      Fmap (factors X (MonoidGamma.push d I)) f (blockMap X d I S x) := by
  funext t
  change coord (factors X (MonoidGamma.push d I)) (S := T)
      (blockMap X d I T (Fmap (factors X I) (sourceSupportMap d f) x)) t =
    coord (factors X (MonoidGamma.push d I)) (S := T)
      (Fmap (factors X (MonoidGamma.push d I)) f (blockMap X d I S x)) t
  rw [blockMap_apply, coord_Fmap]
  by_cases ht : t.val.succ ∈ f.supp
  · rw [dite_eq_left ht, blockMap_apply]
    apply congrArg (GradeTree.rankCast X
      (MonoidGamma.push_apply_ne d I (Fin.succ_ne_zero t.val)).symm)
    apply congrArg (blockQuotient d.toFun I.val t.val.succ d.map_zero (Fin.succ_ne_zero _) X)
    funext j
    rw [coord_Fmap]
    have hj : (blockSourceIndex d T t j).val.succ ∈ (sourceSupportMap d f).supp := by
      apply (sourceSupportMap_mem d f _ (Fin.succ_ne_zero _)).mpr
      rw [blockSourceIndex_image]
      exact ⟨ht, Fin.succ_ne_zero _⟩
    rw [dite_eq_left hj]
    rfl
  · rw [dite_eq_right ht]
    have he : (fun j : Crd (blockSubset d.toFun t.val.succ) ↦
        coord (factors X I) (Fmap (factors X I) (sourceSupportMap d f) x)
          (blockSourceIndex d T t j)) =
      ptF (factors X I) (blockSubset d.toFun t.val.succ) := by
      funext j
      rw [coord_Fmap]
      have hj : (blockSourceIndex d T t j).val.succ ∉ (sourceSupportMap d f).supp := by
        intro hh
        have hmem := ((sourceSupportMap_mem d f _ (Fin.succ_ne_zero _)).mp hh).1
        rw [blockSourceIndex_image] at hmem
        exact ht hmem
      rw [dite_eq_right hj]
      rfl
    rw [he, blockQuotient_point, GradeTree.rankCast_point]
    rfl

end StableAdams.BlockQuotientDescent
