module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.OperatorBarMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the rank-`k` family of a singular simplex under simplicial operators
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1}) (k : ℕ)

/-- The affine map of parameter simplices induced by a simplicial operator. -/
def simplexParameterMap {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) : C(simplexParameter r, simplexParameter q) :=
  ⟨_, stdSimplex.continuous_map θ.toOrderHom⟩

theorem selfEqRankParamChain_map {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (s : (selfEqRankSing X k) _⦋q⦌)
    (u : simplexParameter r) :
    selfEqRankParamChain X k ((selfEqRankSing X k).map θ.op s) u =
      (selfEqRankMonoidAction X k).actionCat.levelMap θ
        (selfEqRankParamChain X k s (simplexParameterMap θ u)) :=
  congrArg ((selfEqRankMonoidAction X k).actionCat.levelMap θ)
    (TopCat.toSSetObjEquivSet_naturality_apply θ s u)


/-- The family of the restricted simplex at `i` is the monoid element of the arrow
`θ 0 ⟶ θ i` of the string of `s` at the pushed-forward parameter. -/
theorem selfEqRankFamily_map_arr {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (s : (selfEqRankSing X k) _⦋q⦌)
    (i : Fin (r + 1)) (u : simplexParameter r) :
    selfEqRankFamily X k ((selfEqRankSing X k).map θ.op s) i u =
      (show PUnit.{2} × SM X k from
        KArrowCat.arr (selfEqRankParamChain X k s (simplexParameterMap θ u))
          (θ.toOrderHom 0) (θ.toOrderHom i) (θ.toOrderHom.monotone (Fin.zero_le i))).2 := by
  rw [show selfEqRankFamily X k ((selfEqRankSing X k).map θ.op s) i u =
      (show PUnit.{2} × SM X k from KArrowCat.arr
        (selfEqRankParamChain X k ((selfEqRankSing X k).map θ.op s) u) 0 i (Fin.zero_le i)).2 from rfl,
    selfEqRankParamChain_map]
  rfl

/-! ### Power operators -/

variable [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

end StableAdams.EvenPicardSpectrum.MayRectification
