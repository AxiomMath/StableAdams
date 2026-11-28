module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Restriction
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Label
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.FiberIdentity
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.FiberLaws
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]
  (J : Vec 1) (g : GK (rankOneFactors X J))

private theorem nativePowerOperator_singleton_one {q r : ℕ} (v : ⦋r⦌ ⟶ ⦋q⦌)
    {is : List ℕ} {k : ℕ} (hk : is = [k]) (a : C(simplexParameter q, SM X is.sum))
    (ha : ∀ t, a t = 1) :
    HEq (maySingularPowerOperatorOfSimplex X v is a)
      (maySingularPowerOperatorOfSimplex X v [k] (ContinuousMap.const (simplexParameter q) 1)) := by
  subst is
  exact heq_of_eq (congrArg (maySingularPowerOperatorOfSimplex X v [k]) (ContinuousMap.ext ha))

theorem mayF4NativeFiberArrow_initial (j : Fin 1) :
    HEq (mayOperatorBarFiberArrow X (SimplexCategory.δ (n := 0) 1) (mayF4BarEdge X J g) j)
      (maySingularPowerOperatorOfSimplex X (SimplexCategory.δ (n := 0) 1) [J.1 j.succ]
        (ContinuousMap.const (simplexParameter 1) 1)) := by
  let s := mayF4BarEdge X J g
  let is := mayOperatorBarFiberRanks X s 0 j
  let h := mayOperatorBarFiberRanks_sum X s 0 j
  let a := mayOperatorBarFiberLabel X s 0 j
  let v := SimplexCategory.δ (n := 0) 1
  have hJ : mayOperatorBarGrade X s = J := mayF4BarGrade X J g
  have hR : is = [J.1 j.succ] :=
    (mayOperatorBarFiberRanks_zero X s j).trans (congrArg (fun I : Vec 1 ↦ [I.1 j.succ]) hJ)
  have ha : ∀ t, a t = 1 := mayOperatorBarFiberLabel_ident X s j
  have hcast : ∀ {b c : ℕ} (e : b = c) (a : C(simplexParameter 1, SM X b)),
      (∀ t, a t = 1) → (∀ t, (e ▸ a : C(simplexParameter 1, SM X c)) t = 1) := by
    intro b c e a ha
    subst c
    exact ha
  change HEq (maySingularPowerOperatorOfSimplex X v is (h.symm ▸ a)) _
  exact nativePowerOperator_singleton_one X v hR _ (hcast h.symm a ha)

end StableAdams.EvenPicardSpectrum.MayRectification
