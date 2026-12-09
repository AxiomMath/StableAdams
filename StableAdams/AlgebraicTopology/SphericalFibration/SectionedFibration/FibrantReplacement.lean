module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.Functor
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseIso
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.EquivalenceInvariance
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedFibrationInvariance
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

theorem RF_projection_kan (A : RigSObj.{u}) (n : ℕ) (I : Vec n) (S : RS n) :
    SSet.modelCategoryQuillen.J.rlp (rretr (RF.obj A).X I S) :=
  (SSet.modelCategoryQuillen.fibration_iff _).1
    ((HomotopicalAlgebra.fibration_iff _).2 (R_isRigidReedyReplacement.proj_fib A n I S))

theorem replaced_isSectioned_iff {A B : RigSObj.{u}} (f : A ⟶ B)
    (hf : RigSObj.IsEquiv f) (X : SmashPow.PtSSet.{u}) :
    IsSectioned X (RF.obj A) ↔ IsSectioned X (RF.obj B) :=
  isSectioned_iff (RF.map f) (isEquiv_RF_map hf)
    (RF_projection_kan A) (RF_projection_kan B) X

theorem replacement_isSectioned_iff (A : RigSObj.{u})
    (hA : ∀ (n : ℕ) (I : Vec n) (S : RS n),
      SSet.modelCategoryQuillen.J.rlp (rretr A.X I S))
    (X : SmashPow.PtSSet.{u}) :
    IsSectioned X A ↔ IsSectioned X (RF.obj A) :=
  isSectioned_iff (ηR.app A) (isEquiv_ηR A) hA (RF_projection_kan A) X

theorem replaced_isSectioned_zigzag {A B : RigSObj.{u}}
    (h : RigSObj.WeaklyEquivalent A B) (X : SmashPow.PtSSet.{u}) :
    IsSectioned X (RF.obj A) ↔ IsSectioned X (RF.obj B) := by
  induction h with
  | rel A B h =>
    obtain ⟨f, hf⟩ := h
    exact replaced_isSectioned_iff f hf X
  | refl A => exact Iff.rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih jk => exact ih.trans jk

end StableAdams.SectionedFibrationInvariance
