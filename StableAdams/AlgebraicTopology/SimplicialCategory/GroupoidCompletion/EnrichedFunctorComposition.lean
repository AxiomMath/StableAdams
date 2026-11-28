module

public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.Translation
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.DegreewiseFactorization
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.TransportAlongIso
public import StableAdams.AlgebraicTopology.SimplicialCategory.DwyerKanFree

@[expose] public section

/-!
# Simplicial functors preserve composition simplexwise

For a simplicial functor `F : C ⥤ D` of simplicial categories (`Category.{u}`,
`SSet.{u}`-enriched), `map_comp_app` evaluates the compatibility of `F` with enriched composition
at a pair of `n`-simplices `σ ∈ C(x, a)_n`, `τ ∈ C(a, b)_n`: `F` sends their composite to the
composite of `F σ` and `F τ`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory EnrichedCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.EnrichedFunctorComposition

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
  StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0 StableAdams.GammaSpaceHomotopyTheory.DwyerKanFreeMap StableAdams.GammaSpaceHomotopyTheory.InvertibleVertexTranslation StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison

variable {C D : Type u} [Category.{u} C] [SimplicialCategory C] [Category.{u} D]
  [SimplicialCategory D]

lemma map_comp_app (F : EnrichedFunctor SSet.{u} C D) (x a b : C) (n : SimplexCategoryᵒᵖ)
    (σ : (EnrichedCategory.Hom (V := SSet.{u}) x a).obj n)
    (τ : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj n) :
    (F.map x b).app n ((eComp SSet.{u} x a b).app n (σ, τ)) =
      (eComp SSet.{u} (F.obj x) (F.obj a) (F.obj b)).app n
        ((F.map x a).app n σ, (F.map a b).app n τ) :=
  congrArg (fun φ => φ.app n (σ, τ)) (F.map_comp x a b)

variable {U : DegMarking C}

end StableAdams.GammaSpaceHomotopyTheory.EnrichedFunctorComposition
