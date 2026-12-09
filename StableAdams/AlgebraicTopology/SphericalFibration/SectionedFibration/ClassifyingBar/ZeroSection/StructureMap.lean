module

public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.EvaluationWeakEquivalence
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.Functoriality
import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.Diagram
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection StableAdams.SectionedFibrationClassification.CBar.KCK
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})

/-- At every support, the actual insertion followed by the actual projection is the identity. -/
theorem insProj_rigid_singNerve {n : ℕ} (I : Vec n) (S : RS n) :
    (insBar A X I S).functor.singNerveMap ≫
      (projBar A X I S).functor.singNerveMap = 𝟙 _ := by
  have h : KCorrK.comp (projBar A X I S) (insBar A X I S) = KCorrK.idData _ _ :=
    kcorrK_ext (funext fun p => Prod.ext (restrictS_insertPt S p.1) rfl) rfl rfl
  rw [← KCorrK.singNerveMap_comp_corr, h, KCorrK.singNerveMap_id_corr]

private theorem insProj_rigid_cast {n : ℕ} (I : Vec n) {S T : RS n} (h : S = T) :
    (insBar A X I S).functor.singNerveMap ≫ (projBar A X I T).functor.singNerveMap =
      eqToHom (congrArg (fun U ↦ (rigidBar A X I U).singNerve) h) := by
  subst T
  simpa only [eqToHom_refl] using insProj_rigid_singNerve A X I S

private theorem rigidCast_ins {n : ℕ} (I : Vec n) {S T : RS n} (h : S = T) :
    eqToHom (congrArg (fun U ↦ (rigidBar A X I U).singNerve) h) ≫
        (insBar A X I T).functor.singNerveMap =
      (insBar A X I S).functor.singNerveMap := by
  subst T
  simp

/-- A pointed map sends the zero rigid support to the zero rigid support at every grade. -/
theorem imU_zeroRS {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    imU d I (zeroRS m) = zeroRS n :=
  RigidSubset.ext (imageRS_zero d I)

variable (hA : IsSectioned X A) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)

/-- The actual operator on zero-section coefficient bars, in the target's literal zero support. -/
def zeroRigidBarMap :
    (rigidBar A X I (zeroRS m)).singNerve ⟶
      (rigidBar A X (MonoidGamma.push d I) (zeroRS n)).singNerve :=
  (insBar A X I (zeroRS m)).functor.singNerveMap ≫
    (coefTwoSidedBarMap A X hA d I).functor.singNerveMap ≫
      (projBar A X (MonoidGamma.push d I) (zeroRS n)).functor.singNerveMap

/-- This operator is the prescribed corrected rigid map, with only the zero-support cast. -/
theorem zeroRigidBarMap_eq_rigid :
    zeroRigidBarMap A X hA d I =
      (coefTwoSidedBarMapRig A X hA d I (zeroRS m)).functor.singNerveMap ≫
        eqToHom (congrArg (fun S ↦ (rigidBar A X (MonoidGamma.push d I) S).singNerve)
          (imU_zeroRS d I)) := by
  rw [zeroRigidBarMap, ← Category.assoc, coefTwoSidedBarMap_ins_singNerve, Category.assoc,
    insProj_rigid_cast A X _ (imU_zeroRS d I)]

/-- The corrected zero-section operators commute with the actual inclusions into the full bars. -/
theorem zeroRigidBarMap_ins :
    zeroRigidBarMap A X hA d I ≫
        (insBar A X (MonoidGamma.push d I) (zeroRS n)).functor.singNerveMap =
      (insBar A X I (zeroRS m)).functor.singNerveMap ≫
        (coefTwoSidedBarMap A X hA d I).functor.singNerveMap := by
  rw [zeroRigidBarMap_eq_rigid, Category.assoc, rigidCast_ins A X _ (imU_zeroRS d I)]
  exact (coefTwoSidedBarMap_ins_singNerve A X hA d I (zeroRS m)).symm

private theorem sourceSupport_zeroRS :
    sourceSupport d (zeroRS n) = zeroRS m := by
  apply RigidSubset.ext
  ext i
  simp [sourceSupport, RigidSubset.mem_pullback, zeroRS]

private theorem evalAug_structural_zero (U : RS m) (hU : U = zeroRS m)
    (hS : (imageRS d I U).carrier ⊆ (zeroRS n).carrier) :
    evalAug A X I U ≫ TopCat.toSSet.map
        (TopCat.ofHom (structural A.X d I U (zeroRS n) hS)) =
      evalAug A X I (zeroRS m) ≫
        TopCat.toSSet.map (SSet.toTop.map (SectionMaps.baseAct A.X d I)) := by
  subst U
  rfl

/-- Zero-section evaluation intertwines the corrected operator and the original zero-section map. -/
theorem zeroRigidBarMap_eval :
    zeroRigidBarMap A X hA d I ≫ rigidEvalAug A X (MonoidGamma.push d I) (zeroRS n) =
      rigidEvalAug A X I (zeroRS m) ≫
        TopCat.toSSet.map (SSet.toTop.map (SectionMaps.baseAct A.X d I)) := by
  let J := MonoidGamma.push d I
  let T := zeroRS n
  let U := sourceSupport d T
  let F := (coefTwoSidedBarMap A X hA d I).functor.singNerveMap
  let f := structural A.X d I U T (image_sourceSupport_le d I T)
  have he : F ≫ evalAug A X J T = evalAug A X I (zeroRS m) ≫
      TopCat.toSSet.map (SSet.toTop.map (SectionMaps.baseAct A.X d I)) := by
    calc
      _ = (F ≫ (evalFunctor A X J T).singNerveMap) ≫ (discCat.singIso inferInstance).hom :=
        (Category.assoc _ _ _).symm
      _ = ((evalFunctor A X I U).singNerveMap ≫ (discMap f).singNerveMap) ≫
          (discCat.singIso inferInstance).hom :=
        congrArg (· ≫ (discCat.singIso inferInstance).hom) (evalAug_corr A X hA d I T)
      _ = evalAug A X I U ≫ TopCat.toSSet.map (TopCat.ofHom f) := by
        rw [Category.assoc, discMap_singIso, ← Category.assoc]
        rfl
      _ = _ := evalAug_structural_zero A X d I U (sourceSupport_zeroRS d) _
  change zeroRigidBarMap A X hA d I ≫ (insBar A X J T).functor.singNerveMap ≫
    evalAug A X J T = ((insBar A X I (zeroRS m)).functor.singNerveMap ≫
      evalAug A X I (zeroRS m)) ≫ _
  rw [← Category.assoc, zeroRigidBarMap_ins, Category.assoc, he, Category.assoc]

end StableAdams.SectionedFibrationClassification.CBar
