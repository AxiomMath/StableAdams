module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonProductInvariance
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.StructuralSmashInvariance
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FibrantReplacement
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.TeichFrob
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace

noncomputable section

namespace StableAdams.SectionedFibrationClassification.CBar

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

variable
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "Bpre" => AFS.afsObj (kapAn p E eP eS eE e₁ e₃)
local notation "R₁" => Constr.RF.obj Bpre

/-- RF supplies the projection clause and lets the original squares certify the fibre maps. -/
theorem original_literal_rf_isSectioned_of_clauses {X : SmashPow.PtSSet.{1}}
    (hSpecial : (R₁).G.E.IsSpecial)
    (hModel : ∀ (n : ℕ) (I : Vec n), HasFibreModel (R₁).X n I X)
    (hProduct : ∀ (n : ℕ) (I : Vec n) (S : Rig n),
      StableAdams.SectionedFibrationInvariance.ProductCartesian (R₁).X n I S)
    (hSmash : ∀ {m k : ℕ} (d : FinPt.of m ⟶ FinPt.of k) (I : Vec m)
      (s : Fin (k + 1)), s ≠ 0 → StableAdams.SectionedFibrationInvariance.StructuralCartesian (R₁).X d I s) :
    IsSectioned X R₁ := by
  have hf := StableAdams.SectionedFibrationInvariance.RF_projection_kan Bpre
  refine ⟨hSpecial, hf, hModel, ?_, ?_⟩
  · intro n I
    exact (StableAdams.SectionedFibrationInvariance.clause2_iff_cartesian (R₁).X n I hf).2 (hProduct n I)
  · intro m k d I s hs
    exact (StableAdams.SectionedFibrationInvariance.clause3_iff_cartesian (R₁).X d I s
      (hf m I) (hf k _ _)).2 (hSmash d I s hs)

end StableAdams.SectionedFibrationClassification.CBar
