module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.RankOneFiberArrows
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.AdamsSelfEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.FiberHomotopyFunctor
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.LoopCoordinateOfFrame
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The degree of a `ψ^q` frame label

Reference: Kitchloo, Theorem 5.11 and Theorem 5.12.

`IsPsiFrameLabel p q hpq g` says that `g` is the vertical label of an actual ψ^q frame of the
literal RF rank-one fibre, and `psiFrameLabel_exists` gives such a label.

`psiFrameLabel_hdeg`: for such a label, every fold-transport loop at a unit mark has unit
coordinate `q`. The proof uses `originalUnitFoldLoopCoord_of_selectedFrame_H2`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.PicardFundamentalGroup StableAdams.PicardCoreUnitCoordinate StableAdams.PicardGammaSpace
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.SectionedFibrationClassification.QCat
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.RankOneFiberDegree StableAdams.SectionedSmashFibration.Fibrewise
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero

open scoped unitInterval

noncomputable section
set_option quotPrecheck false

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

open StableAdams.EvenPicardSpectrum.MayRectification

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

local notation "Xs" => singularLocalTwoSphere p

/-- At a ψ^q frame label, every fold-transport loop at a unit mark has unit coordinate `q`. -/
theorem psiFrameLabel_hdeg (hpq : p ≠ q) {g : GK (rankOneFactors (singularLocalTwoSphere p) rankOne)}
    (hg : IsPsiFrameLabel p q hpq g)
    (u : InvertibleComponents.vertex (qP (Pp p) (hmP p)) 1)
    (hu : InvertibleComponents.Unit (qP (Pp p) (hmP p)) u)
    (W : CofSp) (z : (K (Pp p) (hmP p)) _⦋0⦌) (ell : (Core.LMap z z) _⦋0⦌)
    (j : (foldPhi p).obj (vF (Pp p) (hmP p) z) ≅
      obP p W ⊗ obP p (asCofSpectrum (nativeRankOneSingular Xs)))
    (hclass : (foldPhi p).map (cls (loopEdgeX (coreIncl (S := InvertibleFiberCore.invertibleFull
        (Pp p) (hmP p))) z ell)) =
      j.hom ≫ (obP p W ◁ (obPF p).map (nativeRankOneSuspendedLabel Xs
        (mayF4RankOneLabel Xs rankOne g rfl))) ≫ j.inv)
    (e : (K (Pp p) (hmP p)) _⦋1⦌) (he₀ : (K (Pp p) (hmP p)).δ 1 e = z)
    (he₁ : (K (Pp p) (hmP p)).δ 0 e = coreVertex (Pp p) (hmP p) u)
    (loopU : (Core.LMap (coreVertex (Pp p) (hmP p) u) (coreVertex (Pp p) (hmP p) u)) _⦋0⦌)
    (hσ : picardLoopEdgeEquiv (Pp p) (hmP p) _ (SSet.π₀.mk loopU) =
      congPath (Pp p) (hmP p) e he₀ he₁ (picardLoopEdgeEquiv (Pp p) (hmP p) z (SSet.π₀.mk ell))) :
    (origUnitLoopCoord p hu (SSet.π₀.mk loopU) : StableAdams.ArithmeticFractureSquare.PLocal.R p) = q := by
  obtain ⟨-, -, -, -, -, -, -, -, hs, -, -⟩ := hg
  exact originalUnitFoldLoopCoord_of_selectedFrame_H2 p q _ rfl (hs 0)
    W z ell j hclass hu e he₀ he₁ loopU hσ

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
