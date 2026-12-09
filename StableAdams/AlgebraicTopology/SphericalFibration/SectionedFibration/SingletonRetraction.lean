module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Set Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration.SingletonRetractionLift

theorem proj_image_full {n : ℕ} (I : Vec n) (S : RS n) (j : Fin n)
    (hj : j.succ ∈ S.carrier) :
    imageRS (FinPt.proj n j) I S = fullRS 1 := by
  apply RigidSubset.ext
  ext b
  constructor
  · intro _
    exact Finset.mem_univ _
  · intro _
    apply mem_rigidImage.2
    by_cases hb : b = 0
    · exact Or.inl hb
    · have hb1 : b = 1 := by fin_cases b <;> simp_all
      subst b
      refine Or.inr ⟨by decide, ⟨j.succ, hj, by simp [FinPt.proj]⟩, ?_⟩
      intro a ha
      by_cases h : a = j.succ
      · exact Or.inl (h ▸ hj)
      · simp [FinPt.proj, h] at ha

theorem proj_image_sing {n : ℕ} (I : Vec n) (j : Fin n) :
    imageRS (FinPt.proj n j) I (sing j) = fullRS 1 :=
  proj_image_full I (sing j) j (by simp [sing])

variable {G : GradedGamma.{u}} (A : RigS G) {n : ℕ} (I : Vec n)
  (S : RS n) (j : Crd S)

theorem singleton_retr_eq_lift :
    (A.sec n I).map (retrS S j) ≫ SectionedGammaSpace.singletonMap A n I j.val =
      SectionMaps.liftTo A (FinPt.proj n j.val) I S (fullRS 1) (le_fullRS _ _) := by
  have hj : (sing j.val).carrier ⊆ S.carrier := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact S.base_mem
    · exact (Finset.mem_singleton.1 ha) ▸ j.property
  have e : (retr (rigidImage_mono hj) :
      imageRS (FinPt.proj n j.val) I S ⟶ imageRS (FinPt.proj n j.val) I (sing j.val)) ≫
        incl (le_fullRS _ _) = incl (le_fullRS _ _) := by
    apply RigidSubset.hom_ext
    simp only [comp_supp, retr, incl]
    rw [Finset.inter_self, proj_image_sing, proj_image_full I S j.val j.property]
  change (A.sec n I).map (retr hj) ≫
      (A.lift (FinPt.proj n j.val) I (sing j.val) ≫
        (A.sec 1 _).map (incl (le_fullRS _ _))) = _
  rw [← Category.assoc, A.lift_lower (FinPt.proj n j.val) I hj, Category.assoc,
    ← Functor.map_comp, e]
  rfl

end StableAdams.SectionedSmashFibration.SingletonRetractionLift
