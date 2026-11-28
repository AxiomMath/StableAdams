module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.MappingSimplex
import all StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.IdentityFamily

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal StableAdams.SmashingLocalization.symSimplicial CategoryTheory.eHomEquiv

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SimplicialCategory Topology
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SmashingLocalization

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

open private nativeSpectrumFamily_zero zeroParameter from StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family

private theorem nativeSpectrumFamily_ignore (K : SSet.{0}) (A : PtSSet.{0}) :
    nativeSpectrumFamily (ignoreFamilyParameter K A) =
      isTerminalTensorUnit.from K ≫ eId SSet.{0} ((Lfree 0).obj A) := by
  let j : K ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let f := ignoreFamilyParameter (Δ[0] : SSet.{0}) A
  have family : ignoreFamilyParameter K A = PtSSet.smashMap (PtSSet.plus.map j) (𝟙 A) ≫ f :=
    NatTrans.ext (funext fun _ => PointedSmash.hom_ext fun t _ => by cases t <;> rfl)
  have atZero : VEnr.tA A ≫ PtSSet.braidHom A (PtSSet.plus.obj Δ[0]) ≫ f = 𝟙 A :=
    NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun _ => rfl))
  have evaluation := nativeSpectrumFamily_zero f
  have image := (congrArg (Lfree 0).map atZero).trans ((Lfree 0).map_id A)
  have unit :
      zeroParameter ≫ nativeSpectrumFamily f = eId SSet.{0} ((Lfree 0).obj A) :=
    evaluation.trans ((congrArg (eHomEquiv SSet.{0} (X := (Lfree 0).obj A)
      (Y := (Lfree 0).obj A)) image).trans (eHomEquiv_id SSet.{0} ((Lfree 0).obj A)))
  have terminal : j = isTerminalTensorUnit.from K ≫ zeroParameter :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  calc
    _ = j ≫ nativeSpectrumFamily f := (congrArg nativeSpectrumFamily family).trans
      (nativeSpectrumFamily_parameter j f).symm
    _ = isTerminalTensorUnit.from K ≫ (zeroParameter ≫ nativeSpectrumFamily f) :=
      (congrArg (· ≫ nativeSpectrumFamily f) terminal).trans (Category.assoc _ _ _)
    _ = _ := congrArg (isTerminalTensorUnit.from K ≫ ·) unit

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

/-- The constant identity label gives the enriched unit at every
simplicial parameter. -/
theorem nativePositiveEnrichedLabel_one (m q : ℕ) :
    nativePositiveEnrichedLabel X
        (ContinuousMap.const (simplexParameter q) (1 : SM X (m+1))) =
      (isTerminalTensorUnit.from (Δ[q] : SSet.{0})) ≫ eId SSet.{0}
        ((Lfree 0).obj (maySingularPower (smallPointed X) (m+1))) :=
  (congrArg nativeSpectrumFamily (maySingularPowerFamily_one X q (m+1))).trans
    (nativeSpectrumFamily_ignore (Δ[q] : SSet.{0}) _)

end StableAdams.EvenPicardSpectrum.MayRectification
