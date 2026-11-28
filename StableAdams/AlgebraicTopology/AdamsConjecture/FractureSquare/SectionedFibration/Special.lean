module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.SegalCondition
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ProductCartesian
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationInvariance

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.SectionedFibrationClassification.CBar

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

private abbrev TopGL (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) := glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT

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
local notation "L" => componentwisePLocalization p (TopGL eT₃)

variable (hLadder : RigSObj.WeaklyEquivalent (AFS.afsObj (kapAn p E eP eS eE e₁ e₃))
    (componentwisePLocalization p (TopGL eT₃)))

include hLadder in
/-- Specialness of the original universe-one RF object along the literal Adams ladder. -/
theorem original_literal_rf_isSpecial : (R₁).G.E.IsSpecial := by
  have hTop : SegalWeak (TopGL eT₃) := StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval.topGL_segalWeak eT₃
  have hW : RigSObj.WeaklyEquivalent R₁ L :=
    .trans _ _ _ (.symm _ _ (.rel _ _ ⟨Constr.ηR.app Bpre, Constr.isEquiv_ηR Bpre⟩)) hLadder
  exact isSpecial_of_segalWeak ((segalWeak_transfer hW).2 (segalWeak_componentwisePLocalization p _ hTop))

include hLadder in
/-- The original Sectioned source with its prescribed marked fibre model as input. -/
theorem original_literal_rf_isSectioned_of_marked_model {X : SmashPow.PtSSet.{1}}
    (hModel : ∀ (n : ℕ) (I : Vec n), HasFibreModel (R₁).X n I X) :
    IsSectioned X R₁ :=
  original_literal_rf_isSectioned_of_special_and_model p E eP eS eE e₁ e₃ eT₃ hLadder
    (original_literal_rf_isSpecial p E eP eS eE e₁ e₃ eT₃ hLadder) hModel

end Literal

end StableAdams.SectionedFibrationClassification.CBar
