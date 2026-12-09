module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.Cocartesian
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.RelativeCoreLift
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Localization.Sphere.TwoSphere.LocalSuspensionSpectrum
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.LevelwiseWeakEquivalence
import StableAdams.Topology.Sphere.CubeQuotient.TopCatSphere
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.VertexInvertible
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.FirstPowerRealization
import StableAdams.AlgebraicTopology.Localization.UniverseInvariance
import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.SingularSimplexSmall
import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.RealizedMultiplication
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory Topology SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.PicardGammaSpace StableAdams.AlgebraicPermutativeCategories.PicardCore
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SmashingLocalization StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
open StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private def basedHomeo {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} {b : B} (e : A ≃ₜ B) (he : e a = b) : BasedHomotopyEquiv A B a b where
  toFun := ⟨e, e.continuous⟩
  invFun := ⟨e.symm, e.symm.continuous⟩
  map_base := he
  inv_map_base := by
    change e.symm b = a
    rw [← he, e.symm_apply_apply]
  left := (ContinuousMap.HomotopyRel.refl (ContinuousMap.id A) _).cast
    (ContinuousMap.ext (fun x ↦ (e.symm_apply_apply x).symm)) rfl
  right := (ContinuousMap.HomotopyRel.refl (ContinuousMap.id B) _).cast
    (ContinuousMap.ext (fun x ↦ (e.apply_symm_apply x).symm)) rfl

instance singularLocalTwoSphere_small (p : ℕ) [Fact p.Prime] (U : SimplexCategoryᵒᵖ) :
    Small.{0} ((toSSet.obj (singularLocalTwoSphere p)).obj U) := by
  letI : Small.{0} euclideanRankOneSphere.carrier := by
    change Small.{0} (ULift.{1} (StableAdams.AlgebraicPermutativeCategories.Sph 2))
    infer_instance
  exact strictSphereSing_small (SP p) euclideanRankOneSphere U

private theorem nativeUnary_model (p : ℕ) [Fact p.Prime] :
    Nonempty (BasedHomotopyEquiv (commonRealPointed (singularLocalTwoSphere p) 0).X
      (localizedSphere p) (commonRealPointed (singularLocalTwoSphere p) 0).pt
      (localizedSphere p).pt) := by
  let X := singularLocalTwoSphere p
  let e₀ := smallPowerTensorHomeo X 0
  have h₀ : e₀.symm (rpt (smallPointed X) 1) = rpt X 1 :=
    (congrArg e₀.symm (smallPowerTensorHomeo_point X 0)).symm.trans (e₀.symm_apply_apply _)
  let e₁ := unaryRealHomeo X
  obtain ⟨e₂, _⟩ := exists_original_strict_sphere_counit_equiv p
  let A : PtSp.{0} := StableAdams.LocalizationTelescopeStages.UnitTransport.forget.obj originalSphere
  let e₃ : A.carrier ≃ₜ euclideanRankOneSphere.carrier := cubeSphereEuclidean 1
  have h₃ : e₃ A.base = euclideanRankOneSphere.base := cubeSphereEuclidean_base 1
  obtain ⟨e₄, _, _⟩ := exists_basedEquiv_strictLocalization (SP p) A euclideanRankOneSphere e₃ h₃
  exact ⟨(basedHomeo e₀.symm h₀).trans
    ((basedHomeo e₁ (unaryRealHomeo_base X)).trans (e₂.trans e₄.symm))⟩

private theorem unary_isPic_of_model (p : ℕ) [Fact p.Prime] (Y : PtTop.{0})
    (model : BasedHomotopyEquiv Y.X (localizedSphere p) Y.pt (localizedSphere p).pt) :
    IsPicSpectrum p (asCofSpectrum (PtTop.sing Y)) := by
  let T := localizedSphere p
  let Z : PtTop.{0} := ⟨TopCat.of T, T.pt⟩
  let f : PtTop.sing Y ⟶ PtTop.sing Z := PtTop.singMap ⟨model.toFun, model.map_base⟩
  let h : ContinuousMap.HomotopyEquiv Y.X T :=
    ⟨model.toFun, model.invFun, ⟨model.left.toHomotopy⟩, ⟨model.right.toHomotopy⟩⟩
  have he : SSetW.IsWeakEquivalence (toSSet.map f) :=
    StableAdams.ConnectiveComplexKTheory.isWeakEquivalence_toSSet_map (TopCat.ofHom model.toFun)
      (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
        (StableAdams.ArithmeticFractureSquare.Serre.isCubicalWeakEquivalence_of_homotopyEquiv h))
  letI : IsIso ((obPF p).map (asCofSpectrumMap f)) :=
    obPF_inverts p _ (asCofSpectrumMap_WCW p f he)
  let e : obP p (asCofSpectrum (PtTop.sing Y)) ≅
      obP p (asCofSpectrum (PtTop.sing Z)) :=
    asIso ((obPF p).map (asCofSpectrumMap f))
  let e' : obP p (asCofSpectrum (PtTop.sing Z)) ≅ obP p (SA (SA (𝟙_ CofSp))) :=
    (originalEtaIso p).symm ≪≫ theta2 p
  obtain ⟨R, ⟨er⟩⟩ := susp_isInv p (SA (𝟙_ CofSp)) (suspUnit_isInv p)
  exact isPic_of_isInv p _ ⟨R, ⟨whiskerRightIso (e ≪≫ e') R ≪≫ er⟩⟩

theorem originalJ_nativeUnary_isPic (p : ℕ) [Fact p.Prime] :
    IsPicSpectrum p (asCofSpectrum (PtTop.sing (commonRealPointed (singularLocalTwoSphere p) 0))) := by
  obtain ⟨e⟩ := nativeUnary_model p
  exact unary_isPic_of_model p _ e

theorem originalJ_nativeMay_vertexPredicate (p : ℕ) [Fact p.Prime]
    (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p))
    (v : nerve (simplexCategoryOf (mayOperatorBar (singularLocalTwoSphere p))) _⦋0⦌) :
    vertexPredicate (proj (specY (WJp p))) (pres_monoidal p)
      ((relativeLift (proj (specY (WJp p))) (mayOperatorBarSpectrumOverBase (singularLocalTwoSphere p) p h).left
        (mayOperatorBarSpectrumOverBase_coCartesian (singularLocalTwoSphere p) p h)).app _ v) :=
  mayOperatorBarSpectrumOverBase_vertexPredicate (singularLocalTwoSphere p) p h
    (originalJ_nativeUnary_isPic p) v

end StableAdams.EvenPicardSpectrum.MayRectification
