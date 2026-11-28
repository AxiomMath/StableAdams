module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.TopologicalGL
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.MayFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.RigidBundleDiagram
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLRigidInclusion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The D-side comparison `glMay → rigid` as a natural transformation of sectioned diagrams

* **`mayRigNat I : glMayF I ⟶ rigF (Iv I) ⋙ uliftFunctor`**: D-side comparison `mayCmpU I S` (the singular
  nerve of `cmpDHFun I S`), natural for every rigid arrow: retractions by `cmpDH_retr` (with `retrDR_eq_realLower`),
  inclusions by `cmpDH_incl`;
* **`weq_mayRigNat`**: it is a weak equivalence at every section (`weq_glMayU_rigidGL`).
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop StableAdams.ArithmeticFractureSquare.FdCoord
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {n : ℕ} (I : Vec n)

theorem dsing_eq_singNerveMap {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B) : dsing Φ = Φ.singNerveMap := rfl

set_option maxHeartbeats 4000000 in
theorem cmp_incl {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    (glMayF I).map (incl h) ≫ mayCmpU I T =
      mayCmpU I S ≫ SSet.uliftFunctor.{1, 0}.map ((rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)).map (incl h)) := by
  rw [glMayF_map, mayMapU_incl, rigF_map_incl]
  have e1 : (raiseJ (vecI I) (nz_mono h)).singNerveMap ≫ (cmpDHFun I T).singNerveMap =
      (cmpDHFun I S).singNerveMap ≫ (inclGLF I h).singNerveMap := by
    rw [← ContArrowFunctor.singNerveMap_comp, ← ContArrowFunctor.singNerveMap_comp, cmpDH_incl]
  exact ((SSet.uliftFunctor.{1, 0}.map_comp _ _).symm.trans (congrArg SSet.uliftFunctor.{1, 0}.map e1)).trans
    (SSet.uliftFunctor.{1, 0}.map_comp _ _)

set_option maxHeartbeats 4000000 in
theorem cmp_retr {S T : RS n} (h : T.carrier ⊆ S.carrier) :
    (glMayF I).map (retr h) ≫ mayCmpU I T =
      mayCmpU I S ≫ SSet.uliftFunctor.{1, 0}.map ((rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)).map (retr h)) := by
  rw [glMayF_map, mayMapU_retr, rigF_map_retr]
  exact (mayCmp_sq I S T).symm

set_option maxHeartbeats 4000000 in
/-- **The D-side comparison as a natural transformation of sectioned diagrams.** -/
def mayRigNat : glMayF I ⟶ rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) ⋙ SSet.uliftFunctor.{1, 0} where
  app S := mayCmpU I S
  naturality S T f := by
    have h1 : (glMayF I).map f = (glMayF I).map (retr (T := ⟨f.supp, f.base_mem⟩) f.le_src) ≫
        (glMayF I).map (incl (S := ⟨f.supp, f.base_mem⟩) f.le_tgt) := by
      rw [← Functor.map_comp, ← rigid_factor]
    have h2 : (rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)).map f =
        (rigF _).map (retr (T := ⟨f.supp, f.base_mem⟩) f.le_src) ≫
          (rigF _).map (incl (S := ⟨f.supp, f.base_mem⟩) f.le_tgt) := by
      rw [← Functor.map_comp, ← rigid_factor]
    change (glMayF I).map f ≫ mayCmpU I T =
      mayCmpU I S ≫ SSet.uliftFunctor.{1, 0}.map ((rigF (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I)).map f)
    exact (congrArg (· ≫ mayCmpU I T) h1).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (cmp_incl I _)).trans <| (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (cmp_retr I _)).trans <| (Category.assoc _ _ _).trans <|
      congrArg (mayCmpU I S ≫ ·) ((SSet.uliftFunctor.{1, 0}.map_comp _ _).symm.trans
        (congrArg SSet.uliftFunctor.{1, 0}.map h2.symm))

theorem weq_mayRigNat (S : RS n) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((mayRigNat I).app S) :=
  weq_glMayU_rigidGL I S

end StableAdams.SectionedFibrationClassification.FracQ
