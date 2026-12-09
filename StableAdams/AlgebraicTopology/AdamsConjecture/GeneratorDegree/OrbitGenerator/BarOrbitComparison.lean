module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The corrected-bar Adams endomorphism and the rank-one closing loop

Reference: Kitchloo, proof of Theorem 5.11.

* `barGammaAdams`: the corrected-bar Adams endomorphism, `rfZeroRigidBarGammaAdams` of the
  arithmetic fracture object `arithmeticFractureBGL` and its Adams map `fracAdamsMap`;
* `originalClosingLoop y cy`: the rank-one closing loop of the original strict cylinder, for a
  vertex `y` and an edge `cy` from `f₁ y` to `y`.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open CategoryTheory.Limits StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SequentialDerivedCoequalizer StableAdams.FreeSequentialSpectra
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : StableAdams.ArithmeticFractureSquare.ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (e₁ eE e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (X : SmashPow.PtSSet.{1})
  (hRF : IsSectioned X (Constr.RF.obj (arithmeticFractureBGL p E eP eS e₁ eE e₃)))
  (hAdams : RigSObj.IsEquiv (Constr.RF.map (fracAdamsMap p E eP eS e₁ eE e₃)))

/-- The corrected-bar Adams endomorphism. -/
abbrev barGammaAdams :=
  rfZeroRigidBarGammaAdams (arithmeticFractureBGL p E eP eS e₁ eE e₃) (fracAdamsMap p E eP eS e₁ eE e₃) X hRF hAdams

/-- The rank-one closing loop of the original strict cylinder. -/
abbrev originalClosingLoop
    (y : (StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.X₁ p E eP eS eE e₁ e₃) _⦋0⦌)
    (cy : SSet.Edge ((StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.f₁ p E eP eS eE e₁ e₃).app _ y) y) :=
  segalRankOneEdgeClosing p E eP eS eE e₁ e₃
    (gammaBase (𝟙 (StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.base p E eP eS eE e₁ e₃).E)
      (StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.adams p E eP eS eE e₁ e₃).f)
    (gammaEndomorphismEdge (StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.adams p E eP eS eE e₁ e₃).f) y cy

end StableAdams.PLocalStableAdamsConjecture
