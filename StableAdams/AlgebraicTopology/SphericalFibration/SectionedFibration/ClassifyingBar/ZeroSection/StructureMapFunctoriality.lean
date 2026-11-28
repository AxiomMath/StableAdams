module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.StructureMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.Functoriality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (hA : IsSectioned X A)

private abbrev zeroRigidBarNerve (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (n : ℕ) (I : Vec n) : SSet.{u} := (rigidBar A X I (zeroRS n)).singNerve

private def zeroBarMapTo (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (hA : IsSectioned X A) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (J : Vec n) (hJ : MonoidGamma.push d I = J) : (zeroRigidBarNerve A X m I) ⟶ (zeroRigidBarNerve A X n J) :=
  (insBar A X I (zeroRS m)).functor.singNerveMap ≫
    (coefTwoSidedBarMapTo A X hA d I J hJ).functor.singNerveMap ≫
      (projBar A X J (zeroRS n)).functor.singNerveMap

private theorem zeroBarMapTo_eq_cast (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (hA : IsSectioned X A) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (J : Vec n) (hJ : MonoidGamma.push d I = J) :
    zeroBarMapTo A X hA d I J hJ =
      zeroRigidBarMap A X hA d I ≫ eqToHom (congrArg (fun K ↦ (zeroRigidBarNerve A X n K)) hJ) := by
  subst J
  simp only [zeroBarMapTo, zeroRigidBarMap, coefTwoSidedBarMapTo_rfl, eqToHom_refl,
    Category.comp_id]

/-- The identity of the actual corrected zero-section operator, with the grade cast retained. -/
theorem zeroRigidBarMap_id {m : ℕ} (I : Vec m) :
    zeroRigidBarMap A X hA (𝟙 (FinPt.of m)) I ≫
      eqToHom (congrArg (fun J ↦ (zeroRigidBarNerve A X m J)) (MonoidGamma.push_id I)) = 𝟙 ((zeroRigidBarNerve A X m I)) := by
  rw [← zeroBarMapTo_eq_cast A X hA (𝟙 (FinPt.of m)) I I (MonoidGamma.push_id I),
    zeroBarMapTo, coefTwoSidedBarMap_singNerve_id, Category.id_comp]
  exact insProj_rigid_singNerve A X I (zeroRS m)

/-- Composition of the actual corrected zero-section operators uses the grade of the composite. -/
theorem zeroRigidBarMap_comp {m n k : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (e : FinPt.of n ⟶ FinPt.of k) (I : Vec m) :
    zeroRigidBarMap A X hA d I ≫
        zeroRigidBarMap A X hA e (MonoidGamma.push d I) =
      zeroRigidBarMap A X hA (d ≫ e) I ≫
        eqToHom (congrArg (fun J ↦ (zeroRigidBarNerve A X k J)) (MonoidGamma.push_comp d e I)) := by
  let J := MonoidGamma.push d I
  let K := MonoidGamma.push e J
  let hK := MonoidGamma.push_comp d e I
  rw [← zeroBarMapTo_eq_cast A X hA (d ≫ e) I K hK]
  change zeroRigidBarMap A X hA d I ≫
      (insBar A X J (zeroRS n)).functor.singNerveMap ≫
        (coefTwoSidedBarMap A X hA e J).functor.singNerveMap ≫
          (projBar A X K (zeroRS k)).functor.singNerveMap =
    (insBar A X I (zeroRS m)).functor.singNerveMap ≫
      (coefTwoSidedBarMapTo A X hA (d ≫ e) I K hK).functor.singNerveMap ≫
        (projBar A X K (zeroRS k)).functor.singNerveMap
  rw [← Category.assoc, zeroRigidBarMap_ins, Category.assoc,
    ← Category.assoc (coefTwoSidedBarMap A X hA d I).functor.singNerveMap, coefTwoSidedBarMap_singNerve_comp]

end StableAdams.SectionedFibrationClassification.CBar
