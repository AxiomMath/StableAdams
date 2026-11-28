module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonProductInvariance
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.StructuralSmashInvariance
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.SectionVertex
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.HomotopyCartesian
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.ZeroGrade
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.GLCollapseSquare
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.Criterion
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.CollapseUnion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.SectionedFibrationClassification
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationInvariance

noncomputable section
set_option quotPrecheck false

namespace StableAdams.SectionedFibrationClassification.CBar

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

private theorem incl_isIso_of_eq {n : ℕ} {U V : RS n}
    (h : U.carrier ⊆ V.carrier) (e : U = V) : IsIso (incl h : U ⟶ V) := by
  subst V
  have he : (incl h : U ⟶ U) = 𝟙 U := RigidSubset.hom_ext rfl
  rw [he]
  infer_instance

private theorem retr_isIso_of_eq {n : ℕ} {U V : RS n}
    (h : V.carrier ⊆ U.carrier) (e : U = V) : IsIso (retr h : U ⟶ V) := by
  subst V
  have he : (retr h : U ⟶ U) = 𝟙 U := RigidSubset.hom_ext rfl
  rw [he]
  infer_instance

theorem componentwisePLocalization_sec_map (p : ℕ) [Fact p.Prime] (A : RigSObj.{1}) {n : ℕ} (I₀ : Vec n)
    {S₁ S₂ : RS n} (g : S₁ ⟶ S₂) :
    ((componentwisePLocalization p A).X.sec n I₀).map g = (pUFunctor p).map (SR.map ((A.X.sec n I₀).map g)) := rfl

theorem weq_componentwisePLocalization_sec_map (p : ℕ) [Fact p.Prime] (A : RigSObj.{1}) {n : ℕ} (I₀ : Vec n)
    {S₁ S₂ : RS n} (g : S₁ ⟶ S₂) (hg : SSetW.IsWeakEquivalence ((A.X.sec n I₀).map g)) :
    SSetW.IsWeakEquivalence (((componentwisePLocalization p A).X.sec n I₀).map g) := by
  rw [componentwisePLocalization_sec_map]
  exact weq_pU_map p _ (weq_SR_map _ hg)

section Supports

variable {m k : ℕ} (d : FinPt.of m ⟶ FinPt.of k) (I : Vec m)
  (s : Fin (k + 1)) (hs : s ≠ 0)

local notation "U" => blockSubset d.toFun s
local notation "V" => targetSingleton s
local notation "J" => MonoidGamma.push d I
local notation "T" => imageRS d I U
local notation "T₀" => imageRS d I (zeroRS m)

private theorem block_eq : U = FracQ.blockRS d s := by
  apply RigidSubset.ext
  ext t
  exact mem_pointedFibre.trans FracQ.mem_blockRS.symm

include hs in
private theorem image_block_eq_singleton (hne : ∃ t, d.toFun t = s) : T = V := by
  obtain ⟨t, ht⟩ := hne
  have hm : s ∈ (T).carrier := mem_rigidImage.2 (.inr
    ⟨hs, ⟨t, mem_pointedFibre.2 (.inr ht), ht⟩,
      fun a ha ↦ .inl (mem_pointedFibre.2 (.inr ha))⟩)
  apply RigidSubset.ext
  apply Finset.Subset.antisymm (SectionMaps.block_image_le d I s)
  intro a ha
  change a ∈ ({0, s} : Finset (Fin (k + 1))) at ha
  rcases Finset.mem_insert.1 ha with h | h
  · rw [h]
    exact (T).base_mem
  · rw [Finset.mem_singleton.1 h]
    exact hm

private theorem image_block_eq_zero (he : ¬ ∃ t, d.toFun t = s) : T = zeroRS k := by
  apply RigidSubset.ext
  apply Finset.Subset.antisymm _ (zeroRS_le _ _)
  intro a ha
  rcases mem_rigidImage.1 ha with h | ⟨h0, ⟨t, htU, ht⟩, _⟩
  · exact Finset.mem_singleton.2 h
  · rcases mem_pointedFibre.1 htU with rfl | h
    · exact (h0 (ht.symm.trans d.map_zero)).elim
    · exact (he ⟨t, h⟩).elim

include hs in
private theorem pushed_block_grade_zero (he : ¬ ∃ t, d.toFun t = s) : (J).val s = 0 := by
  rw [MonoidGamma.push_apply_ne d I hs]
  have hem : Finset.univ.filter (fun t ↦ d.toFun t = s) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.2 fun t ht ↦ he ⟨t, (Finset.mem_filter.1 ht).2⟩
  rw [hem, Finset.sum_empty]

private theorem target_retr_compare {G : GradedGamma.{1}} (A : RigS G) :
    tgtRetr A d I U ≫ (A.sec k J).map (incl (SectionMaps.image_zero_le d I)) =
      (A.sec k J).map (incl (SectionMaps.block_image_le d I s)) ≫ rretr A J V := by
  dsimp only [tgtRetr, rretr]
  refine ((A.sec k J).map_comp _ _).symm.trans
    ((congrArg (A.sec k J).map ?_).trans ((A.sec k J).map_comp _ _))
  apply RigidSubset.hom_ext
  change (T₀).carrier ∩ (T₀).carrier = (T).carrier ∩ (zeroRS k).carrier
  rw [Finset.inter_self, imageRS_zero, Finset.inter_eq_right.2 (zeroRS_le k T)]

private theorem localized_zero_singleton_retr_weak (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hJs : (J).val s = 0) :
    SSetW.IsWeakEquivalence (rretr (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X J V) := by
  let B := glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT
  let f := rretr B.X J V
  have h : SSetW.IsWeakEquivalence f := by
    by_cases hJ : J = zv (FinPt.of k)
    · letI : IsIso f := isIso_of_lsub (lsub_glDiskRigidSections_zero eT J hJ V)
        (lsub_glDiskRigidSections_zero eT J hJ (zeroRS k)) f
        (StableAdams.ArithmeticFractureSquare.FdCoord.glDiskRigidSections_top_vtx eT k J V)
      exact SSetW.isWeakEquivalence_of_isIso _
    · refine FracQ.weq_glDiskRigidSections_retr_allZero eT J hJ V (zeroRS k) (zeroRS_le k V) rfl ?_
      intro t ht
      change t ∈ ({0, s} : Finset (Fin (k + 1))) at ht
      rcases Finset.mem_insert.1 ht with h | h
      · rw [h]
        exact (J).property
      · rw [Finset.mem_singleton.1 h]
        exact hJs
  exact weq_componentwisePLocalization_sec_map p B J _ h

private theorem block_incl_weak {G : GradedGamma.{1}} (A : RigS G)
    (hr : SSetW.IsWeakEquivalence (tgtRetr A d I U))
    (hb : SSetW.IsWeakEquivalence ((A.sec k J).map (incl (SectionMaps.image_zero_le d I))))
    (hQ : SSetW.IsWeakEquivalence (rretr A J V)) :
    SSetW.IsWeakEquivalence ((A.sec k J).map (incl (SectionMaps.block_image_le d I s))) := by
  apply SSetW.IsWeakEquivalence.of_comp_left hQ
  exact (congrArg (fun g ↦ SSetW.IsWeakEquivalence g) (target_retr_compare d I s A)).mp (hr.comp hb)

private theorem structural_of_retr_weak {G : GradedGamma.{1}} (A : RigS G)
    (h : Clause3HC A d I U)
    (ht : SSetW.IsWeakEquivalence ((A.sec k J).map (incl (SectionMaps.block_image_le d I s))))
    (hb : SSetW.IsWeakEquivalence ((A.sec k J).map (incl (SectionMaps.image_zero_le d I)))) :
    StructuralCartesian A d I s := by
  let b := (A.sec k J).map (incl (SectionMaps.image_zero_le d I))
  let t := (A.sec k J).map (incl (SectionMaps.block_image_le d I s))
  let P := rQuotProj A d I U
  let Q := rretr A J V
  let a := structuralQuotientMap A d I s
  let f := SectionMaps.baseAct A d I
  have w : a ≫ Q = P ≫ f := structural_base A d I s
  have H : IsHomotopyCartesian sSetFact Q f a P w :=
    (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence
      (tgtRetr A d I U) (A.lift d I (zeroRS m)) (pd A d I U) P (pd_proj A d I U)
      Q f a P w t (𝟙 _) b (𝟙 _)
      (target_retr_compare d I s A) (by simp [f, b, SectionMaps.baseAct])
      (by simp only [Category.id_comp]; rfl) (by simp)
      ht (SSetW.isWeakEquivalence_id _) hb (SSetW.isWeakEquivalence_id _)).1 h
  change IsHomotopyCartesian sSetFact f Q P a w.symm
  apply (isHomotopyCartesian_iff_realized P Q a f w.symm).2
  apply (isOrdHomotopyCartesian_symm (rz P) (rz Q) (rz a) (rz f)
    (rz_w P Q a f w.symm)).2
  exact (isHomotopyCartesian_iff_realized a f P Q w).1 H

include hs in
private theorem local_structural_of_image_square (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (h : Clause3HC (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X d I U) :
    StructuralCartesian (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X d I s := by
  let A := (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X
  let b := (A.sec k J).map (incl (SectionMaps.image_zero_le d I))
  let t := (A.sec k J).map (incl (SectionMaps.block_image_le d I s))
  have e₀ : T₀ = zeroRS k := RigidSubset.ext (imageRS_zero d I)
  have hb : SSetW.IsWeakEquivalence b := by
    letI := incl_isIso_of_eq (SectionMaps.image_zero_le d I) e₀
    exact SSetW.isWeakEquivalence_of_isIso _
  have ht : SSetW.IsWeakEquivalence t := by
    by_cases he : ∃ j, d.toFun j = s
    · letI := incl_isIso_of_eq (SectionMaps.block_image_le d I s)
        (image_block_eq_singleton d I s hs he)
      exact SSetW.isWeakEquivalence_of_isIso _
    · letI := retr_isIso_of_eq (rigidImage_mono (zeroRS_le m U))
        ((image_block_eq_zero d I s he).trans e₀.symm)
      exact block_incl_weak d I s (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X
        (SSetW.isWeakEquivalence_of_isIso _) hb
        (localized_zero_singleton_retr_weak d I s p eT (pushed_block_grade_zero d I s hs he))
  exact structural_of_retr_weak d I s A h ht hb

end Supports

private theorem structural_of_zigzag {A B : RigSObj.{1}}
    (h : RigSObj.WeaklyEquivalent A B)
    {m k : ℕ} (d : FinPt.of m ⟶ FinPt.of k) (I : Vec m) (s : Fin (k + 1)) :
    StructuralCartesian A.X d I s ↔ StructuralCartesian B.X d I s := by
  induction h with
  | rel A B h =>
    obtain ⟨f, hf⟩ := h
    exact structural_cartesian_iff d I s (show RigSHom A.X B.X from f) hf
  | refl A => exact Iff.rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih₁ ih₂ => exact ih₁.trans ih₂

section Literal

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

local notation "Bpre" => AFS.afsObj (kapAn p E eP eS eE e₁ e₃)
local notation "R₁" => Constr.RF.obj Bpre
local notation "L" => componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)

variable (hLadder : RigSObj.WeaklyEquivalent (AFS.afsObj (kapAn p E eP eS eE e₁ e₃))
    (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)))

include hLadder in
private theorem rf_ladder : RigSObj.WeaklyEquivalent R₁ L :=
  .trans _ _ _ (.symm _ _ (.rel _ _ ⟨Constr.ηR.app Bpre, Constr.isEquiv_ηR Bpre⟩)) hLadder

include hLadder in
/-- The exact singleton-target structural square on the literal RF object in positive grade. -/
theorem original_literal_rf_structural_pos {m k : ℕ} (d : FinPt.of m ⟶ FinPt.of k)
    (I : Vec m) (hI : I ≠ zv (FinPt.of m)) (s : Fin (k + 1)) (hs : s ≠ 0) :
    StructuralCartesian (R₁).X d I s := by
  let U := blockSubset d.toFun s
  have hBase : Clause3HC (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃).X d I U := by
    rw [show U = FracQ.blockRS d s from block_eq d s]
    exact FracQ.clause3HC_glDiskRigidSections_block d I hs eT₃ hI
  have hLoc : Clause3HC (L).X d I U :=
    StableAdams.ArithmeticFractureSquare.SerreLocal.clause3HC_componentwisePLocalization_glDiskRigidSections_of_base p eT₃ d hI U hBase
  have hW := rf_ladder p E eP eS eE e₁ e₃ eT₃ hLadder
  exact (structural_of_zigzag hW d I s).2
    (local_structural_of_image_square d I s hs p eT₃ hLoc)

include hLadder in
/-- Apply the sealed Sectioned constructor using the structural square in each grade. -/
theorem original_literal_rf_isSectioned_of_product_and_model {X : SmashPow.PtSSet.{1}}
    (hSpecial : (R₁).G.E.IsSpecial)
    (hModel : ∀ (n : ℕ) (I : Vec n), HasFibreModel (R₁).X n I X)
    (hProduct : ∀ (n : ℕ) (I : Vec n) (S : Rig n), ProductCartesian (R₁).X n I S) :
    IsSectioned X R₁ := by
  refine original_literal_rf_isSectioned_of_clauses
    p E eP eS eE e₁ e₃ hSpecial hModel hProduct ?_
  intro m k d I s hs
  by_cases hI : I = zv (FinPt.of m)
  · have hLoc := StableAdams.ArithmeticFractureSquare.FdCoord.clause3HC_componentwisePLocalization_glDiskRigidSections_zero_all p eT₃ d I hI
      (blockSubset d.toFun s)
    exact (structural_of_zigzag (rf_ladder p E eP eS eE e₁ e₃ eT₃ hLadder) d I s).2
      (local_structural_of_image_square d I s hs p eT₃ hLoc)
  · exact original_literal_rf_structural_pos p E eP eS eE e₁ e₃ eT₃ hLadder d I hI s hs

end Literal

end StableAdams.SectionedFibrationClassification.CBar
