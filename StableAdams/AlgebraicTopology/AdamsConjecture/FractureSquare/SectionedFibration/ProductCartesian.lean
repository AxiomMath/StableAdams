module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonProductInvariance
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.SectionVertex
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.HomotopyCartesian
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.StructuralCartesian
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonRetraction
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.GammaSpaceHomotopyTheory.SpecialPathConeClosure
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationInvariance

set_option backward.isDefEq.respectTransparency false

noncomputable section
set_option quotPrecheck false

namespace StableAdams.SectionedFibrationClassification.CBar

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

universe u

private theorem sprodLift_proj_id' (k : ℕ) :
    ∀ (A : Fin k → SSet.{u}), sprodLiftU (projU A) = 𝟙 (sprodU A) := by
  induction k with
  | zero => intro A; exact toUnit_unique _ _
  | succ k ih =>
    intro A
    let B := fun t : Fin k ↦ A t.succ
    change lift (fst (A 0) (sprodU B))
      (sprodLiftU fun i ↦ snd (A 0) (sprodU B) ≫ projU B i) = 𝟙 _
    rw [← comp_sprodLiftU, ih B, Category.comp_id, lift_fst_snd]

private theorem sprodLift_proj_id {k : ℕ} (A : Fin k → SSet.{u}) :
    sprodLiftU (projU A) = 𝟙 (sprodU A) :=
  sprodLift_proj_id' k A

private def sprodPiIso {k : ℕ} (A : Fin k → SSet.{u}) : sprodU A ≅ SSetPi A where
  hom := slift (projU A)
  inv := sprodLiftU (sπ (A := A))
  hom_inv_id := by
    simp only [comp_sprodLiftU, slift_π, sprodLift_proj_id]
  inv_hom_id := by
    apply shom_ext
    intro i
    simp only [Category.assoc, slift_π, Category.id_comp, sprodLiftU_projU]

private def orderedIndexIso {k : ℕ} {ι : Type} (e : Fin k ≃ ι) (A : ι → SSet.{u}) :
    sprodU (fun i ↦ A (e i)) ≅ SSetPi A :=
  sprodPiIso (fun i ↦ A (e i)) ≪≫ (reindexIso e A).symm

private theorem orderedIndexIso_proj {k : ℕ} {ι : Type} (e : Fin k ≃ ι) (A : ι → SSet.{u})
    (i : Fin k) :
    (orderedIndexIso e A).hom ≫ sπ (e i) = projU (fun j ↦ A (e j)) i := by
  have hr : (reindexIso e A).hom ≫ sπ i = sπ (e i) := slift_π _ _
  change ((sprodPiIso (fun j ↦ A (e j))).hom ≫ (reindexIso e A).inv) ≫ sπ (e i) = _
  rw [← hr, Category.assoc, Iso.inv_hom_id_assoc]
  exact slift_π _ _

private def productCompare {k : ℕ} {ι : Type} (e : Fin k ≃ ι) {A B : ι → SSet.{u}}
    (c : ∀ j, A j ⟶ B j) : sprodU (fun i ↦ A (e i)) ⟶ SSetPi B :=
  (orderedIndexIso e A).hom ≫ spiMap c

private theorem productCompare_proj {k : ℕ} {ι : Type} (e : Fin k ≃ ι) {A B : ι → SSet.{u}}
    (c : ∀ j, A j ⟶ B j) (i : Fin k) :
    productCompare e c ≫ sπ (e i) = projU (fun j ↦ A (e j)) i ≫ c (e i) := by
  rw [productCompare, Category.assoc, spiMap_π, ← Category.assoc, orderedIndexIso_proj]

private theorem incl_isIso_of_support_eq {n : ℕ} {S T : RS n}
    (h : S.carrier ⊆ T.carrier) (he : S = T) : IsIso (incl h : S ⟶ T) := by
  subst T
  have h' : (incl h : S ⟶ S) = 𝟙 _ := RigidSubset.hom_ext rfl
  rw [h']
  infer_instance

section Supports

variable {G : GradedGamma.{u}} (A : RigS G) {n k : ℕ}
  (I : Vec n) (S : RS n) (e : Fin k ≃ Crd S)

local notation "dπ(" j ")" => FinPt.proj n (j : Crd S).val
local notation "Jπ(" j ")" => singletonGrade n I (j : Crd S).val

private def totalInclusion (j : Crd S) :
    (A.sec 1 (Jπ(j))).obj (imageRS (dπ(j)) I S) ⟶ singletonTotal A n I j.val :=
  (A.sec 1 (Jπ(j))).map (incl (le_fullRS _ _))

private def baseInclusion (j : Crd S) :
    (A.sec 1 (Jπ(j))).obj (imageRS (dπ(j)) I (zeroRS n)) ⟶ singletonBase A n I j.val :=
  (A.sec 1 (Jπ(j))).map (incl (SectionMaps.image_zero_le (dπ(j)) I))

private theorem target_product_retr_compare (j : Crd S) :
    tgtRetr A (dπ(j)) I S ≫ baseInclusion A I S j =
      totalInclusion A I S j ≫ singletonProjection A n I j.val := by
  rw [baseInclusion, totalInclusion]
  change (A.sec 1 (Jπ(j))).map _ ≫ (A.sec 1 (Jπ(j))).map _ =
    (A.sec 1 (Jπ(j))).map _ ≫ (A.sec 1 (Jπ(j))).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply RigidSubset.hom_ext
  change (imageRS (dπ(j)) I (zeroRS n)).carrier ∩ (imageRS (dπ(j)) I (zeroRS n)).carrier =
    (imageRS (dπ(j)) I S).carrier ∩ (zeroRS 1).carrier
  rw [Finset.inter_self, imageRS_zero, Finset.inter_eq_right.2 (zeroRS_le 1 _)]

private theorem literal_product_of_enumerated_square
    (h : Clause2HC A I S (fun i ↦ dπ(e i))) : ProductCartesian A n I S := by
  classical
  let ds : Fin k → (FinPt.of n ⟶ FinPt.of 1) := fun i ↦ dπ(e i)
  let f := singProd I (zeroRS n) ds A
  let q := sprodMapU fun i ↦ tgtRetr A (ds i) I S
  let b := rretr A I S
  let a := singProd I S ds A
  have w : a ≫ q = b ≫ f := singProd_retrU A I S ds
  have ht : IsHomotopyCartesian sSetFact f q b a w.symm := by
    apply (isHomotopyCartesian_iff_realized b q a f w.symm).2
    apply (isOrdHomotopyCartesian_symm (rz b) (rz q) (rz a) (rz f)
      (rz_w b q a f w.symm)).2
    exact (isHomotopyCartesian_iff_realized a f b q w).1 h
  let cB := productCompare e (baseInclusion A I S)
  let cE := productCompare e (totalInclusion A I S)
  have hB : SSetW.IsWeakEquivalence cB := by
    unfold cB productCompare
    apply (SSetW.isWeakEquivalence_of_isIso (orderedIndexIso e _).hom).comp
    apply isWeakEquivalence_spiMap
    intro j
    letI := incl_isIso_of_support_eq (SectionMaps.image_zero_le (dπ(j)) I)
      (RigidSubset.ext (imageRS_zero (dπ(j)) I))
    exact SSetW.isWeakEquivalence_of_isIso ((A.sec 1 (Jπ(j))).map _)
  have hE : SSetW.IsWeakEquivalence cE := by
    unfold cE productCompare
    apply (SSetW.isWeakEquivalence_of_isIso (orderedIndexIso e _).hom).comp
    apply isWeakEquivalence_spiMap
    intro j
    letI := incl_isIso_of_support_eq (le_fullRS _ _)
      (SingletonRetractionLift.proj_image_full I S j.val j.property)
    exact SSetW.isWeakEquivalence_of_isIso ((A.sec 1 (Jπ(j))).map _)
  have hbase : f ≫ cB = productBaseArrow A n I S := by
    apply shom_ext
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    change (singProd I (zeroRS n) ds A ≫ productCompare e (baseInclusion A I S)) ≫
      sπ (e i) = _
    rw [Category.assoc, productCompare_proj, ← Category.assoc]
    rw [singProd, sprodLiftU_projU, productBaseArrow, slift_π] <;> rfl
  have htotal : a ≫ cE = productTotalArrow A n I S := by
    apply shom_ext
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    change (singProd I S ds A ≫ productCompare e (totalInclusion A I S)) ≫
      sπ (e i) = _
    rw [Category.assoc, productCompare_proj, ← Category.assoc]
    rw [singProd, sprodLiftU_projU, productTotalArrow, productArrow, slift_π]
    exact (SingletonRetractionLift.singleton_retr_eq_lift A I S (e i)).symm
  have hproj : q ≫ cB = cE ≫ productProjection A n I S := by
    apply shom_ext
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    change
      (sprodMapU (fun r ↦ tgtRetr A (ds r) I S) ≫
        productCompare e (baseInclusion A I S)) ≫ sπ (e i) =
      (productCompare e (totalInclusion A I S) ≫ productProjection A n I S) ≫ sπ (e i)
    rw [Category.assoc, productCompare_proj, ← Category.assoc, sprodMapU_projU, Category.assoc,
      target_product_retr_compare A I S (e i)]
    symm
    rw [Category.assoc, productProjection, spiMap_π, ← Category.assoc, productCompare_proj,
      Category.assoc]
  unfold ProductCartesian
  exact (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence
    f q b a w.symm _ _ _ _ _ (𝟙 _) cE cB (𝟙 _)
    (by simpa only [Category.id_comp] using hbase) hproj
    (by simp [b]) (by simpa only [Category.id_comp] using htotal)
    (SSetW.isWeakEquivalence_id _) hE hB (SSetW.isWeakEquivalence_id _)).1 ht

end Supports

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
theorem original_literal_rf_product_cartesian (n : ℕ) (I : Vec n) (S : Rig n) :
    ProductCartesian (R₁).X n I S := by
  classical
  let idx : Crd S ≃ {t // t ∈ StableAdams.ConnectiveComplexKTheory.GammaBar.Sv S} :=
    { toFun := fun j ↦ ⟨j.val, (StableAdams.ConnectiveComplexKTheory.GammaBar.mem_Sv S j.val).2 j.property⟩
      invFun := fun j ↦ ⟨j.val, (StableAdams.ConnectiveComplexKTheory.GammaBar.mem_Sv S j.val).1 j.property⟩
      left_inv := fun j ↦ Subtype.ext rfl
      right_inv := fun j ↦ Subtype.ext rfl }
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card (Crd S)) ≃ Crd S) := ⟨(Fintype.equivFin (Crd S)).symm⟩
  let ds : Fin (Fintype.card (Crd S)) → (FinPt.of n ⟶ FinPt.of 1) :=
    fun i ↦ FinPt.proj n (e i).val
  have hLoc : Clause2HC (L).X I S ds :=
    StableAdams.ArithmeticFractureSquare.FdCoord.clause2HC_componentwisePLocalization_glDiskRigidSections_all p eT₃ I S (e.trans idx)
  have hW : RigSObj.WeaklyEquivalent R₁ L :=
    .trans _ _ _ (.symm _ _ (.rel _ _ ⟨Constr.ηR.app Bpre, Constr.isEquiv_ηR Bpre⟩)) hLadder
  have hRF : Clause2HC (R₁).X I S ds := (clause2HC_transfer I S ds hW).2 hLoc
  exact literal_product_of_enumerated_square (R₁).X I S e hRF

include hLadder in
theorem original_literal_rf_isSectioned_of_special_and_model {X : SmashPow.PtSSet.{1}}
    (hSpecial : (R₁).G.E.IsSpecial)
    (hModel : ∀ (n : ℕ) (I : Vec n), HasFibreModel (R₁).X n I X) :
    IsSectioned X R₁ :=
  original_literal_rf_isSectioned_of_product_and_model p E eP eS eE e₁ e₃ eT₃ hLadder
    hSpecial hModel (original_literal_rf_product_cartesian p E eP eS eE e₁ e₃ eT₃ hLadder)

end Literal

end StableAdams.SectionedFibrationClassification.CBar
