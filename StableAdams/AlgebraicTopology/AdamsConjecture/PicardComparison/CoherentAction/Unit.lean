module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.PointedMappingComplex
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.MappingSimplexUnit

@[expose] public section

open CategoryTheory Simplicial Opposite Topology MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU
open StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.SymSp StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SmashingLocalization StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra (SymmetricSpectrum)
open SimplicialCategory

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

open private sing_apply from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.PointedMappingComplex

private theorem yoneda_unit {K : SSet.{0}} {q : ℕ} {f : (Δ[q] : SSet.{0}) ⟶ K}
    {e : 𝟙_ SSet.{0} ⟶ K} (h : f = isTerminalTensorUnit.from _ ≫ e) :
    SSet.yonedaEquiv f = e.app (op ⦋q⦌) PUnit.unit := by
  subst f
  rfl

private theorem lower_full_unit {C : Type 1} [Category.{0} C] [SimplicialCategory C]
    (P : ObjectProperty C) (a : SimplicialFull C P) (q : ℕ) :
    (lid.{1, 1} (O := ULiftEnr (SimplicialFull C P)) q a).down =
      (eId SSet.{0} a.obj).app (op ⦋q⦌) PUnit.unit := rfl

private theorem eId_app_heq {C : Type 1} [Category.{0} C] [SimplicialCategory C]
    {a b : C} (h : a = b) (q : ℕ) :
    HEq ((eId SSet.{0} a).app (op ⦋q⦌) PUnit.unit)
      ((eId SSet.{0} b).app (op ⦋q⦌) PUnit.unit) := by
  subst b
  rfl

private theorem actionObject_eq (m : ℕ) :
    (nativeMayRawRankActionObject X m).obj =
      (Lfree 0).obj (maySingularPower (smallPointed X) (m + 1)) := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The constant unit label in the precise simplicial coordinates of
`NativeMayRawRankLabelLaws.map_one`. -/
theorem nativeMayRawRankAction_one (m q : ℕ) :
    (nativePositiveEnrichedSingMap X m).app (op ⦋q⦌)
      (((TopCat.of (SM X (m+1))).toSSetObjEquivSet (op ⦋q⦌)).symm
        (ContinuousMap.const (simplexParameter q) 1)) =
      lid.{1, 1} (O := ULiftEnr NativeCofSpectrum) q (nativeMayRawRankActionObject X m) := by
  apply ULift.down_injective
  rw [sing_apply X m, Equiv.apply_symm_apply, lower_full_unit (C := SymmetricSpectrum) IsCof]
  dsimp only [Opposite.unop_op]
  have h := yoneda_unit (nativePositiveEnrichedLabel_one X m q)
  have hs := eId_app_heq (C := SymmetricSpectrum) (actionObject_eq X m).symm q
  have hp := HEq.trans (heq_of_eq h) hs
  apply eq_of_heq
  exact hp

end StableAdams.EvenPicardSpectrum.MayRectification
