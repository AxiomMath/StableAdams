module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.MappingSimplex
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.FamilyProduct
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Multiplicativity
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory Topology
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SmashingLocalization

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private theorem nativeSpectrumFamily_atCommonParameter {K : SSet.{0}} {A B C : PtSSet.{0}}
    (f : PtSSet.smash (PtSSet.plus.obj K) A ⟶ B)
    (g : PtSSet.smash (PtSSet.plus.obj K) B ⟶ C) :
    nativeSpectrumFamily (familyComp f g) =
      lift (𝟙 K) (𝟙 K) ≫ (nativeSpectrumFamily f ⊗ₘ nativeSpectrumFamily g) ≫
        eComp SSet.{0} ((Lfree 0).obj A) ((Lfree 0).obj B) ((Lfree 0).obj C) := by
  have diagonal : familyComp f g =
      PtSSet.smashMap (PtSSet.plus.map (lift (𝟙 K) (𝟙 K))) (𝟙 A) ≫
        nativePointedFamilyProduct f g :=
    NatTrans.ext (funext fun _ => PointedSmash.hom_ext fun t _ => by cases t <;> rfl)
  exact (congrArg nativeSpectrumFamily diagonal).trans (nativeSpectrumFamily_diagonal f g)

/-- The actual positive native spectrum labels preserve the ordered
product of two geometric families at each common parameter. -/
theorem nativePositiveEnrichedLabel_mul {m q : ℕ}
    (g h gh : C(simplexParameter q, SM X (m+1))) (product : ∀ u, gh u = g u * h u) :
    nativePositiveEnrichedLabel X gh =
      lift (𝟙 (Δ[q] : SSet.{0})) (𝟙 (Δ[q] : SSet.{0})) ≫
        (nativePositiveEnrichedLabel X g ⊗ₘ nativePositiveEnrichedLabel X h) ≫
          eComp SSet.{0} ((Lfree 0).obj (maySingularPower (smallPointed X) (m+1)))
            ((Lfree 0).obj (maySingularPower (smallPointed X) (m+1)))
            ((Lfree 0).obj (maySingularPower (smallPointed X) (m+1))) :=
  (congrArg nativeSpectrumFamily (maySingularPowerFamily_mul X g h gh product)).trans
    (nativeSpectrumFamily_atCommonParameter (maySingularPowerFamily X g) (maySingularPowerFamily X h))

end StableAdams.EvenPicardSpectrum.MayRectification
