module

public import StableAdams.AlgebraicTopology.Localization.Sphere.TwoSphere.LocalSuspensionSpectrum
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.GeneratorRelativeCW
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.HomotopyCategoryComparison
public import StableAdams.AlgebraicTopology.SingularHomology.SelfMapDegree.ULift
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.UnitLoopCoordinate
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Topology
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.PicardFundamentalGroup StableAdams.PicardCoreUnitCoordinate
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.LocalSphereUnitEndomorphism StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification.QCat
open scoped Topology.Homotopy TensorProduct
open StableAdams.SectionedFibrationClassification
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.AbelianPresentation StableAdams.ArithmeticFractureSquare.LocalizationCalculus
open StableAdams.LocalizationTelescopeStages.UnitTransport
open StableAdams.ArithmeticFractureSquare.SphereDegreeGen StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing
open TauCeti
open StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

set_option backward.isDefEq.respectTransparency false in
theorem origUnitLoopCoord_of_ulift_pLocalH2 (p s : ℕ) [Fact p.Prime]
    {X : PtCGWH.{0}}
    (model : BasedHomotopyEquiv X (localizedSphere p) X.pt (localizedSphere p).pt)
    (f : X ⟶ X)
    (hH₂ : SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom
        (StableAdams.ArithmeticFractureSquare.StrictLocalization.uliftC.{1} f.toFun)))
      (ModuleCat.of (ULift.{1} (StableAdams.ArithmeticFractureSquare.PLocal.R p))
        (ULift.{1} (StableAdams.ArithmeticFractureSquare.PLocal.R p))) 2 = (s : ℤ) • 𝟙 _)
    {uU : InvertibleComponents.vertex (qP (Pp p) (hmP p)) 1}
    (hU : InvertibleComponents.Unit (qP (Pp p) (hmP p)) uU)
    (σ : (Core.LMap (coreVertex (Pp p) (hmP p) uU)
      (coreVertex (Pp p) (hmP p) uU)) _⦋0⦌)
    {Y : HP p}
    (evaluation : obP p (SA (SA (𝟙_ CofSp))) ⊗ Y ≅ 𝟙_ (HP p))
    (edge : (unitImageIso p hU).inv ≫
        (Φ p).map (cls (loopEdgeX (coreIncl (S := InvertibleFiberCore.invertibleFull
          (Pp p) (hmP p))) _ σ)) ≫ (unitImageIso p hU).hom =
      evaluation.inv ≫
        ((specifiedComparison p model).inv ≫ (sigmaP p).map f ≫
          (specifiedComparison p model).hom) ▷ Y ≫ evaluation.hom) :
    (origUnitLoopCoord p hU (SSet.π₀.mk σ) : StableAdams.ArithmeticFractureSquare.PLocal.R p) = s := by
  have h := StableAdams.PLocalStableAdamsConjecture.homology_scalar_of_ulift (TopCat.ofHom f.toFun) 2 (s : ℤ) hH₂
  exact origUnitLoopCoord_of_pLocalH2 p s model f h hU σ evaluation edge

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
