module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.ParallelPair
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.RankComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.DerivedRank
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.DerivedCoequalizerIso
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial MonoidalCategory Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SequentialDerivedCoequalizer StableAdams.FreeSequentialSpectra StableAdams.SequentialMappingCone.SequentialCone
open WalkingParallelPair WalkingParallelPairHom

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

theorem endpoints_eq_Ho (E : Spectrum.{1}) :
    Ho.map (tensorEndpoint E 0) = Ho.map (tensorEndpoint E 1) := by
  let i := Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences
    (StableAdams.HomotopyCoequalizerCylinder.intervalProjection E) (StableAdams.HomotopyCoequalizerCylinder.projection_weak E)
  have h : ∀ k : Fin 2, Ho.map (tensorEndpoint E k) ≫ i.hom = 𝟙 _ := fun k => by
    change Ho.map _ ≫ Ho.map _ = _
    rw [← Ho.map_comp, StableAdams.HomotopyCoequalizerCylinder.endpoint_projection, Ho.map_id]
  exact (cancel_mono i.hom).1 ((h 0).trans (h 1).symm)

section Generic

variable {R : Stable.{1}} (ψ : R ⟶ R)

abbrev homotopyOrbits : Stable.{1} := derivedFunctor.obj (adamsPair ψ)

def homotopyOrbitInclusion : Ho.obj (R : Spectrum.{1}) ⟶ Ho.obj (homotopyOrbits ψ : Spectrum.{1}) :=
  Ho.map (base (𝟙 (R : Spectrum.{1})) (ψ : (R : Spectrum.{1}) ⟶ R)) ≫ (derivedIso (adamsPair ψ) Ho).hom

theorem homotopyOrbitInclusion_adams : Ho.map (ψ : (R : Spectrum.{1}) ⟶ R) ≫ homotopyOrbitInclusion ψ = homotopyOrbitInclusion ψ := by
  have h0 := derivedIso_endpoint_zero (adamsPair ψ) Ho
  have h1 := derivedIso_endpoint_one (adamsPair ψ) Ho
  have he := endpoints_eq_Ho (R : Spectrum.{1})
  calc Ho.map (ψ : (R : Spectrum.{1}) ⟶ R) ≫ homotopyOrbitInclusion ψ
      = Ho.map (tensorEndpoint (R : Spectrum.{1}) 1) ≫
          (Ho.map (homotopy (𝟙 (R : Spectrum.{1})) (ψ : (R : Spectrum.{1}) ⟶ R)) ≫
            (derivedIso (adamsPair ψ) Ho).hom) := h1.symm
    _ = Ho.map (tensorEndpoint (R : Spectrum.{1}) 0) ≫
          (Ho.map (homotopy (𝟙 (R : Spectrum.{1})) (ψ : (R : Spectrum.{1}) ⟶ R)) ≫
            (derivedIso (adamsPair ψ) Ho).hom) := by rw [he]
    _ = Ho.map (𝟙 (R : Spectrum.{1})) ≫ homotopyOrbitInclusion ψ := h0
    _ = homotopyOrbitInclusion ψ :=
      (congrArg (· ≫ homotopyOrbitInclusion ψ) (Ho.map_id (R : Spectrum.{1}))).trans (Category.id_comp _)

variable {S : Spectrum.{1}} (e : Ho.obj (R : Spectrum.{1}) ≅ Ho.obj S)

def hoConjugate : Ho.obj S ⟶ Ho.obj S := e.inv ≫ Ho.map (ψ : (R : Spectrum.{1}) ⟶ R) ≫ e.hom

theorem hoConjugate_square : e.hom ≫ hoConjugate ψ e = Ho.map (ψ : (R : Spectrum.{1}) ⟶ R) ≫ e.hom :=
  Iso.hom_inv_id_assoc _ _

def homotopyOrbitInclusionOfIso : Ho.obj S ⟶ Ho.obj (homotopyOrbits ψ : Spectrum.{1}) := e.inv ≫ homotopyOrbitInclusion ψ

theorem homotopyOrbitInclusionOfIso_adams : hoConjugate ψ e ≫ homotopyOrbitInclusionOfIso ψ e = homotopyOrbitInclusionOfIso ψ e := by
  simp only [hoConjugate, homotopyOrbitInclusionOfIso, Category.assoc, Iso.hom_inv_id_assoc]
  rw [homotopyOrbitInclusion_adams]

theorem homotopyOrbitInclusionOfIso_iso : e.hom ≫ homotopyOrbitInclusionOfIso ψ e = homotopyOrbitInclusion ψ :=
  Iso.hom_inv_id_assoc _ _

end Generic

end StableAdams.PLocalStableAdamsConjecture

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

namespace StableAdams.PLocalStableAdamsConjecture

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : StableAdams.ArithmeticFractureSquare.ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS₁ eS eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (e₁ eE e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (v : 𝟙_ SSet.{1} ⟶ (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))
  (eH₁ eH eH₃ : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL₁ eL eL₃ : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hαS : AlphaWeak p _ goodFactors_SN) (hαE : AlphaWeak p _ goodFactors_EN)
  (hαG : AlphaWeak p _ goodFactors_DGL) (hpq : p ≠ q)
  (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))
  (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))

abbrev segalAdams : (GammaSpace.nabla (GradedGamma.E
      (StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.base p E eP eS eE e₁ e₃)) : Stable.{1}) ⟶
    (GammaSpace.nabla (GradedGamma.E
      (StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.base p E eP eS eE e₁ e₃)) : Stable.{1}) :=
  GammaSpace.nablaMap (GradedHom.f (StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.adams p E eP eS eE e₁ e₃))

def kuOrbitIncl : Ho.obj (kuLocalRankPullback p : Spectrum.{1}) ⟶
    Ho.obj (homotopyOrbits (segalAdams p E eP eS e₁ eE e₃) : Spectrum.{1}) :=
  homotopyOrbitInclusionOfIso (segalAdams p E eP eS e₁ eE e₃)
    (segalSelectedIso p E eP eS₁ eS eS₃ e₁ eE e₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz
      hαS hαE hαG hpq hzR eT₁ eT₃ hzT)

def kuOrbitRankEquiv (y : (StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
    (cy : SSet.Edge (X := StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.X₁ p E eP eS eE e₁ e₃)
      ((StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y) :
    (homotopyOrbits (segalAdams p E eP eS e₁ eE e₃) : Spectrum.{1}).stableHomotopyGroup 1 ≃+ ℤ :=
  segalOriginalDerivedRankEquiv p E eP eS₁ eS eS₃ e₁ eE e₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz
    hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy

def kuOrbitGenerator (y : (StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
    (cy : SSet.Edge (X := StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.X₁ p E eP eS eE e₁ e₃)
      ((StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y) :
    (homotopyOrbits (segalAdams p E eP eS e₁ eE e₃) : Spectrum.{1}).stableHomotopyGroup 1 :=
  segalDerivedClosingGenerator p E eP eS e₁ eE e₃ y cy

theorem kuOrbitRankEquiv_generator
    (y : (StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
    (cy : SSet.Edge (X := StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.X₁ p E eP eS eE e₁ e₃)
      ((StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y) :
    kuOrbitRankEquiv p E eP eS₁ eS eS₃ e₁ eE e₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz
        hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy (kuOrbitGenerator p E eP eS e₁ eE e₃ y cy) = 1 :=
  segalOriginalDerivedRankEquiv_generator p E eP eS₁ eS eS₃ e₁ eE e₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃
    e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy

end StableAdams.PLocalStableAdamsConjecture
