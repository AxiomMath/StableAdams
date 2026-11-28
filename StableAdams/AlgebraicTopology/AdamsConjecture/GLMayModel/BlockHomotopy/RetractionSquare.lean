module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.MovingFamilyRetraction
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.Endpoints
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.MaySideRetraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# HU over the target retraction

**`HU_ρ`**: `HU ≫ ulift ρ = (fretr ▷ Δ[1]) ≫ HB`, the retraction square of `clause3HC_glDiskRigidSections_of_secCyl`
(`GSig_retr`, `conjU_retr`, `mayU_plus`, `mayMapU_retr`, the family-homotopy calculus).
-/

open CategoryTheory MonoidalCategory Simplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification.GradedTPC
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop StableAdams.ArithmeticFractureSquare.FdCoord
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.AlgebraicPermutativeCategories.BlockPres

attribute [local irreducible] ContArrowCat.internalNerve TopCat.toSSet ContArrowFunctor.nerveMap

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) {s : Fin (n + 1)} (hs : s ≠ 0)
  (hne : ∃ t, t ≠ 0 ∧ d.toFun t = s)

private theorem comp_obMap_apply {A B C : ContArrowCat.{0}} (F : ContArrowFunctor A B) (G : ContArrowFunctor B C)
    (c : A.Ob) : (F.comp G).obMap c = G.obMap (F.obMap c) := rfl

/-- The two family homotopies over the target retraction agree. -/
theorem famU_retr : famNatHtpy ((hcU d I hs hne).whiskerR (rhoF d I hs)) =
    famNatHtpy ((FamNatCont.const (tauB d I)).whiskerL (lowU d I)) := by
  refine famNatHtpy_congr _ _ (funext (conjU_retr d I hs hne)) (funext (GSig_retr d I hs)) fun t c => ?_
  exact congrArg₂ (fun (y : (rigidGL n (gamI (ptD d.toFun) (rJ I)) ∅).actionCat.Ob)
      (z : GLPlus n (gamI (ptD d.toFun) (rJ I))) =>
      (show (rigidGL n (gamI (ptD d.toFun) (rJ I)) ∅).actionCat.Mor from (y, (a1U d I hs c, z⁻¹))))
    ((congrArg (fun F : ContArrowFunctor _ _ => F.obMap c) (conjU_retr d I hs hne t)).trans
      (comp_obMap_apply (lowU d I) (mayG d I) c)) (mayU_plus d I hs hne c)

/-- **HU over the target retraction**: `HU ≫ ulift ρ = (fretr ▷ Δ[1]) ≫ HB`. -/
theorem HU_ρ : HU d I hs hne ≫ (rigData d I hs).ulift.ρ = (fretr (blockRS d s) (glMayF I) ▷ Δ[1]) ≫ HB d I hs := by
  have hf : fretr (blockRS d s) (glMayF I) = SSet.uliftFunctor.{1, 0}.map (lowU d I (s := s)).singNerveMap :=
    mayMapU_retr I (zeroRS_le m (blockRS d s))
  have h1 : HU d I hs hne ≫ (rigData d I hs).ulift.ρ =
      uliftHtpy (famNatHomotopy ((hcU d I hs hne).whiskerR (rhoF d I hs))) :=
    uliftHtpy_post (rhoF d I hs).singNerveMap _ _ (famNatHtpy_comp _ _).symm
  have h2 : (SSet.uliftFunctor.{1, 0}.map (lowU d I (s := s)).singNerveMap ▷ Δ[1]) ≫ HB d I hs =
      uliftHtpy (famNatHomotopy ((FamNatCont.const (tauB d I)).whiskerL (lowU d I (s := s)))) :=
    uliftHtpy_pre (lowU d I (s := s)).singNerveMap (tauB d I).singHomotopy _
      ((famNatHtpy_precomp _ _).symm.trans (by rw [famNatHtpy_const]; rfl))
  rw [hf]
  exact h1.trans ((uliftHtpy_congr _ _ (famU_retr d I hs hne)).trans h2.symm)

end StableAdams.SectionedFibrationClassification.FracQ
