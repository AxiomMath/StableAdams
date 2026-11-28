module

public import StableAdams.AlgebraicTopology.GammaSpace.Graded.IntegerRank
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSectionNaturality
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSection.WeakEquivalence
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.HomotopyCategory
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral rank along rigid zero-section equivalences

The literal zero-section maps induce equivalences on ordered stable homotopy
and preserve integral grading rank. Rigid zigzags therefore preserve this rank.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open SegalIntegerRank

/-- A sectionwise rigid equivalence gives a stable equivalence of the literal zero spectra. -/
theorem zeroNat_stableWeak {A B : RigSObj.{u}} (h : A ⟶ B)
    (hh : RigSObj.IsEquiv h) :
    Spectrum.IsStableWeakEquivalence (GammaSpace.nablaMap (RigSHom.zeroNat h)) :=
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.levelWeak_le_stableWeak
    (StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.nabla_isLevelWeakEquivalence _ (zeroNat_levelWeak h hh))

/-- The actual zero-section spectrum map induces an additive equivalence in every degree. -/
def zeroNatStableEquiv {A B : RigSObj.{u}} (h : A ⟶ B)
    (hh : RigSObj.IsEquiv h) (q : ℤ) :
    A.X.zeroGamma.nabla.stableHomotopyGroup q ≃+
      B.X.zeroGamma.nabla.stableHomotopyGroup q := by
  letI := zeroNat_stableWeak h hh q
  exact (asIso (stableHomotopyGroupMap (GammaSpace.nablaMap (RigSHom.zeroNat h)) q)).addCommGroupIsoToAddEquiv

/-- The stable equivalence at degree zero preserves the original integral grading rank. -/
theorem zeroNatStableEquiv_rank {A B : RigSObj.{u}} (h : A ⟶ B)
    (hh : RigSObj.IsEquiv h) (a : A.X.zeroGamma.nabla.stableHomotopyGroup 0) :
    gradingRank B.X.zeroGraded (zeroNatStableEquiv h hh 0 a) =
      gradingRank A.X.zeroGraded a :=
  DFunLike.congr_fun (gradingRank_natural (RigSHom.zeroNatGraded h)) a

/-- An actual rigid zigzag induces a rank-preserving equivalence of its zero-section stable groups. -/
theorem zeroRankEquiv_of_weaklyEquivalent {A B : RigSObj.{u}}
    (hAB : RigSObj.WeaklyEquivalent A B) :
    ∃ e : A.X.zeroGamma.nabla.stableHomotopyGroup 0 ≃+
        B.X.zeroGamma.nabla.stableHomotopyGroup 0,
      ∀ a, gradingRank B.X.zeroGraded (e a) = gradingRank A.X.zeroGraded a := by
  induction hAB with
  | rel A B hr =>
      obtain ⟨h, hh⟩ := hr
      exact ⟨zeroNatStableEquiv h hh 0, zeroNatStableEquiv_rank h hh⟩
  | refl A => exact ⟨AddEquiv.refl _, fun _ => rfl⟩
  | symm A B _ ih =>
      obtain ⟨e, he⟩ := ih
      refine ⟨e.symm, fun b => ?_⟩
      simpa only [e.apply_symm_apply] using (he (e.symm b)).symm
  | trans A B C _ _ ih₁ ih₂ =>
      obtain ⟨e₁, he₁⟩ := ih₁
      obtain ⟨e₂, he₂⟩ := ih₂
      exact ⟨e₁.trans e₂, fun a => (he₂ (e₁ a)).trans (he₁ a)⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
