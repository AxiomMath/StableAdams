module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.OperatorArrowTarget
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.LaxTop
import StableAdams.Tactic.Extensions

@[expose] public section


open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ D : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj D)]
  (J : Vec 1) (g : GK (rankOneFactors X J))

set_option maxHeartbeats 1000000 in
theorem nativeF4GrothFiber_source_eq :
    @Eq (SObj CofSp 1)
      (Arrow.mk (nativeF4InitialGrothFiber X J g)).left
      (Arrow.mk (nativeF4TerminalGrothFiber X J g)).left := by
  let θ₀ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 1
  let θ₁ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 0
  let d₀ : CoCart.pt.{1} 1 ⟶ CoCart.pt.{1} 1 := (mayOperatorBarGrothArrowAt X θ₀ (mayF4BarEdge X J g)).base
  let d₁ : CoCart.pt.{1} 1 ⟶ CoCart.pt.{1} 1 := (mayOperatorBarGrothArrowAt X θ₁ (mayF4BarEdge X J g)).base
  have h₀ : d₀ = 𝟙 _ := (Arrow.mk_inj _ _).1 (mayF4NativeGrothArrowAt_base X J g θ₀)
  have h₁ : d₁ = 𝟙 _ := (Arrow.mk_inj _ _).1 (mayF4NativeGrothArrowAt_base X J g θ₁)
  let A : SObj CofSp 1 := mayOperatorBarTuple X (mayF4BarEdge X J g)
  let reindex (k : CoCart.pt.{1} 1 ⟶ CoCart.pt.{1} 1) : SObj CofSp 1 :=
    (push k.down.1 k.down.2).obj A
  change reindex d₀ = reindex d₁
  exact congrArg reindex (h₀.trans h₁.symm)


end StableAdams.EvenPicardSpectrum.MayRectification
