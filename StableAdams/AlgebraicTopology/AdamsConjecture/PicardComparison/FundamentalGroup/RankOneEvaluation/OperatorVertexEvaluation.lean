module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.SelfMapOfRealization
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Restriction
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.ConstantFamilyOperator
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal StableAdams.SmashingLocalization.symSimplicial CategoryTheory.eHomEquiv

open CategoryTheory Simplicial Opposite Topology MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

set_option backward.isDefEq.respectTransparency false in
theorem nativeCofibrantOperator_edge_vertex {n : ℕ} (a : SM X (n + 1)) (v : ⦋0⦌ ⟶ ⦋1⦌) :
    let A := PtTop.sing (commonRealPointed X n)
    maySingularPowerOperatorOfSimplex X v [n + 1] (ContinuousMap.const (simplexParameter 1) a) ≫
      asCofSpectrumMap (cotensorAtVertex (𝟙 ⦋0⦌) A) =
        (ρ_ (asCofSpectrum (ptCotensor (Δ[1] : SSet.{0}) A))).hom ≫
          asCofSpectrumMap (cotensorAtVertex v A ≫ PtTop.singMap (nativeConstantLabelAtPoint X a)) := by
  intro A
  let E := cotensorAtVertex (𝟙 ⦋0⦌) A
  let u := PtTop.singMap (nativeConstantLabelAtPoint X a)
  let op := maySingularPowerOperator X [n + 1] (ContinuousMap.const (simplexParameter 0) a)
  let B := ptCotensor (Δ[1] : SSet.{0}) A
  let C := ptCotensor (Δ[0] : SSet.{0}) A
  let H := asCofSpectrumMap (cotensorRestriction (SSet.stdSimplex.{0}.map v) A) ⊗ₘ 𝟙 (𝟙_ CofSp)
  have h : maySingularPowerOperatorOfSimplex X v [n + 1] (ContinuousMap.const (simplexParameter 1) a) =
      H ≫ op := nativeCofibrantOperator_constant_restriction X (k := n + 1) a v
  have h₁ := congrArg (fun f : orderedSpectrum [B] ⟶ asCofSpectrum C ↦ f ≫ asCofSpectrumMap E) h
  have h₂ := singleton_edge_vertex_eval A v u op (nativeCofibrantOperator_singleton_terminal X a)
  exact h₁.trans h₂

end StableAdams.EvenPicardSpectrum.MayRectification
