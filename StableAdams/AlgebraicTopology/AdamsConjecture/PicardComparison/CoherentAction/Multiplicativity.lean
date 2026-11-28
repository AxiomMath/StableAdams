module

import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.PointedMappingComplex
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Unit
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.MappingSimplexProduct

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SimplicialCategory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.SmashingLocalization StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU StableAdams.SectionedFibrationClassification.Binerve
open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

open private sing_apply from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.PointedMappingComplex

attribute [local instance] symSimplicial

private theorem yoneda_product {K L M : SSet.{0}} {q : ℕ}
    {a : (Δ[q] : SSet.{0}) ⟶ K} {b : (Δ[q] : SSet.{0}) ⟶ L}
    {c : (Δ[q] : SSet.{0}) ⟶ M} {mul : K ⊗ L ⟶ M}
    (h : c = lift (𝟙 (Δ[q] : SSet.{0})) (𝟙 (Δ[q] : SSet.{0})) ≫ (a ⊗ₘ b) ≫ mul) :
    SSet.yonedaEquiv c = mul.app (op ⦋q⦌) (SSet.yonedaEquiv a, SSet.yonedaEquiv b) := by
  subst c
  rfl

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private abbrev singularLabel {m q : ℕ} (a : C(simplexParameter q, SM X (m + 1))) :=
  ((TopCat.of (SM X (m + 1))).toSSetObjEquivSet (op ⦋q⦌)).symm a

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem nativeSingLabel_down {m q : ℕ} (a : C(simplexParameter q, SM X (m + 1))) :
    ((nativePositiveEnrichedSingMap X m).app (op ⦋q⦌) (singularLabel X a)).down =
      SSet.yonedaEquiv (nativePositiveEnrichedLabel X a) := by
  rw [sing_apply X m]
  simp only [singularLabel, Equiv.apply_symm_apply]

private theorem lifted_yoneda_product {D : Type 1} [Category.{0} D] [SimplicialCategory D]
    {Z : D} {q : ℕ} {a b c : (Δ[q] : SSet.{0}) ⟶ sHom Z Z}
    {u v w : (SSet.uliftFunctor.{1,0}.obj (sHom Z Z)).obj (op ⦋q⦌)}
    (ha : u.down = SSet.yonedaEquiv a) (hb : v.down = SSet.yonedaEquiv b)
    (hc : w.down = SSet.yonedaEquiv c)
    (h : c = lift (𝟙 (Δ[q] : SSet.{0})) (𝟙 (Δ[q] : SSet.{0})) ≫ (a ⊗ₘ b) ≫
      eComp SSet.{0} Z Z Z) :
    w = lcomp.{1,1} (O := ULiftEnr D) q (a := Z) (b := Z) (c := Z) u v := by
  apply ULift.down_injective
  change w.down = (eComp SSet.{0} Z Z Z).app (op ⦋q⦌) (u.down, v.down)
  rw [ha, hb, hc]
  exact yoneda_product h

private theorem fullComp {D : Type 1} [Category.{0} D] [SimplicialCategory D]
    {P : ObjectProperty D} (Z : SimplicialFull D P) :
    eComp SSet.{0} Z Z Z = eComp SSet.{0} Z.obj Z.obj Z.obj := rfl

set_option maxHeartbeats 1000000 in
/-- Degreewise multiplication for the literal raw action in the lifted
spectrum enrichment. -/
theorem nativeMayRawRankAction_mul {m q : ℕ}
    (a b c : C(simplexParameter q, SM X (m + 1))) (w : ∀ z, c z = a z * b z) :
    (nativePositiveEnrichedSingMap X m).app (op ⦋q⦌) (singularLabel X c) =
      lcomp.{1, 1} (O := ULiftEnr NativeCofSpectrum) q
        (a := nativeMayRawRankActionObject X m)
        (b := nativeMayRawRankActionObject X m)
        (c := nativeMayRawRankActionObject X m)
        ((nativePositiveEnrichedSingMap X m).app (op ⦋q⦌) (singularLabel X a))
        ((nativePositiveEnrichedSingMap X m).app (op ⦋q⦌) (singularLabel X b)) := by
  refine lifted_yoneda_product (D := NativeCofSpectrum) (Z := nativeMayRawRankActionObject X m)
    (q := q) (a := nativePositiveEnrichedLabel X a) (b := nativePositiveEnrichedLabel X b)
    (c := nativePositiveEnrichedLabel X c)
    (u := (nativePositiveEnrichedSingMap X m).app (op ⦋q⦌) (singularLabel X a))
    (v := (nativePositiveEnrichedSingMap X m).app (op ⦋q⦌) (singularLabel X b))
    (w := (nativePositiveEnrichedSingMap X m).app (op ⦋q⦌) (singularLabel X c)) ?_ ?_ ?_ ?_
  · exact nativeSingLabel_down X (m := m) (q := q) a
  · exact nativeSingLabel_down X (m := m) (q := q) b
  · exact nativeSingLabel_down X (m := m) (q := q) c
  · rw [fullComp]
    exact nativePositiveEnrichedLabel_mul X a b c w

set_option maxHeartbeats 800000 in
/-- The geometric labels satisfy the exact laws used by the raw May
coherent action. -/
theorem nativeMayRawRankAction_laws (m : ℕ) :
    NativeMayRawRankLabelLaws X m (nativePositiveEnrichedSingMap X m) where
  map_one q := nativeMayRawRankAction_one X m q
  map_mul q a b c h := nativeMayRawRankAction_mul X (m := m) (q := q) a b c h

end StableAdams.EvenPicardSpectrum.MayRectification
