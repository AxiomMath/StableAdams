module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.SectionFunctor
public import StableAdams.AlgebraicTopology.Completion.Rational.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.TopologicalStraightening
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.RationalRealizedModel
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational input of `κ₂` on the actual `tauTop`

* `tauTop_app`: the section map of `tauTop` is `collapse (ulift (Wtop.map (homRC τ̃)))`;
* `ratTauW_ulift_iff`: `ulift (Sing (map tauφW))` is a rational homology equivalence iff `ulift (Sing tauΦ)` is;
* **`ratTauTop_iff`**: at a positive grade, `(tauTop eT₁ eT₃ n I).app S` is a rational homology equivalence iff
  `ulift (Sing tauΦ)` is, `tauΦ` being `Q` of the nerve of realized functor
  `|O_J|_{up S} ⋊ N_J → |O_J|_{up S} ⋊ GL_J`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.BKCompleteness
 StableAdams.ArithmeticFractureSquare.PathModels
open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType AnalyticMiddle StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

open StableAdams.ArithmeticFractureSquare.BKRational

variable {n : ℕ} (I : Vec n)

theorem tauTop_app (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (S : RS n) :
    (tauTop eT₁ eT₃ n I).app S = (collapseF (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).map (SSet.uliftFunctor.{1, 0}.map
      (Wtop.map (homRC goodFactors_EN goodFactors_DGL (sphereTauHom (B := specC)) (vecI I) (nz S.carrier)))) := rfl

theorem ratTauW_ulift_iff (S : RS n) :
    IsRatHomologyEquiv (SSet.uliftFunctor.{1, 0}.map
        (TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map (tauφW I S))))) ↔
      IsRatHomologyEquiv (SSet.uliftFunctor.{1, 0}.map (TopCat.toSSet.map (TopCat.ofHom (tauΦ I S)))) :=
  isRat_conj_iff _ _ (SSet.uliftFunctor.{1, 0}.mapIso (enIsoW I S)) (SSet.uliftFunctor.{1, 0}.mapIso (glIsoW I S))
    ((SSet.uliftFunctor.{1, 0}.map_comp _ _).symm.trans ((congrArg SSet.uliftFunctor.{1, 0}.map (tauIsoW_sq I S)).trans
      (SSet.uliftFunctor.{1, 0}.map_comp _ _)))

/-- **The rational input on the actual `tauTop` is the rational homology equivalence of realized map.** -/
theorem ratTauTop_iff (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (S : RS n) (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :
    IsRatHomologyEquiv ((tauTop eT₁ eT₃ n I).app S) ↔
      IsRatHomologyEquiv (SSet.uliftFunctor.{1, 0}.map (TopCat.toSSet.map (TopCat.ofHom (tauΦ I S)))) := by
  refine (isRat_conj_iff _ (SSet.uliftFunctor.{1, 0}.map
      (Wtop.map (homRC goodFactors_EN goodFactors_DGL (sphereTauHom (B := specC)) (vecI I) (nz S.carrier))))
    (collapseIsoOfNot hc _) (collapseIsoOfNot hc _) ?_).trans ?_
  · rw [tauTop_app]
    exact collapseIso_natural hc _
  · rw [wtop_map_tauW]
    exact ratTauW_ulift_iff I S

variable (p : ℕ) [Fact p.Prime]

end StableAdams.ArithmeticFractureSquare.ModP.Et
