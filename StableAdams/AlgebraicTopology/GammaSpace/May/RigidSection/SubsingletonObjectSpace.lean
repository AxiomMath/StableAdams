module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.GradedGammaSpace
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid sections when all singleton spaces are points

For a graded topological permutative category `P` with symmetry labels constant on grades (`hC`) and
pointed labels (`hpt`), put `P' = toFixedSmash hC hpt` and assume that every space `P.X i` is a
subsingleton.

* `resetFwdK_allPts`: every forward reset functor `resetFwdK` of `P'` is the identity;
* `mayRigS_allPts`: for the rigid sections `mayRigS hC hpt`, every section embedding
  `E_I^S(𝐧) → E_I(𝐧)` is an isomorphism and every rigid map commutes with the embeddings, so it is
  the identity under these identifications.
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair StableAdams.GammaSpaceHomotopyTheory
  StableAdams.SectionedFibrationClassification.KBar StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

variable {P : GradedTPC.{0}} (hC : P.ConstantSymmetry) (hpt : StableAdams.ConnectiveComplexKTheory.Graded.PointedLabels P)

/-! ### All singleton spaces points -/

section AllPts

variable (hpts : ∀ i, Subsingleton (P.X i))
include hpts

theorem resetFwdK_allPts {n : ℕ} (I : Vec n) (S : RS n) :
    resetFwdK (P' hC hpt) (toNG I) S = idF _ :=
  kfext (fun a => resetFwd_allPts (P := P' hC hpt) hpts S a) fun f => resetMor_allPts (P := P' hC hpt) hpts S f

/-- **All singleton spaces points: every rigid map is the identity.** Each embedding `E_I^S(𝐧) → E_I(𝐧)` is an
isomorphism, and every rigid map commutes with the embeddings, so it is the identity under them. -/
theorem mayRigS_allPts (n : ℕ) (I : Vec n) :
    (∀ S : RS n, IsIso ((mayRigS hC hpt).emb n I S)) ∧
      ∀ {S T : RS n} (f : S ⟶ T), ((mayRigS hC hpt).sec n I).map f ≫ (mayRigS hC hpt).emb n I T =
        (mayRigS hC hpt).emb n I S := by
  refine ⟨fun S => ?_, fun {S T} f => ?_⟩
  · have e : compK (lowerFwd (P' hC hpt) (toNG I) S) (inclFwd (P' hC hpt) (toNG I) S) = idF _ :=
      kfext (fun a => incl_lower_allPts_ob (P := P' hC hpt) hpts S a)
        fun f => incl_lower_allPts_mor (P := P' hC hpt) hpts S f
    have : IsIso (rigidEmb (P' hC hpt) (toNG I) S) :=
      ⟨⟨rigidProj (P' hC hpt) (toNG I) S, rigidEmb_proj S, sdiag_comp_id _ _ e⟩⟩
    change IsIso (mayEmb hC hpt n I S)
    unfold mayEmb; infer_instance
  · change (fwdSec hC hpt n I).map f ≫ rigidEmb (P' hC hpt) (toNG I) T ≫ (fiberIso P hC hpt I).inv =
      rigidEmb (P' hC hpt) (toNG I) S ≫ (fiberIso P hC hpt I).inv
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (fiberIso P hC hpt I).inv) ?_)
    refine (rigidEmb_natural f).trans ?_
    rw [resetFwdK_allPts hC hpt hpts I (suppRS f), nerveMap_idF, sdiag.map_id]
    exact Category.comp_id _

end AllPts

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
