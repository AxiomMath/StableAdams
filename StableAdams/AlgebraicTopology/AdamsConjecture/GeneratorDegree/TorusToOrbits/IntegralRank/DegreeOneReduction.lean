module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.DifferenceCokernel
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.GradingFiberSimplyConnected
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSection.ZigzagInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsEquivariantObject
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degree-one reduction on the original Adams ladder

The retained rigid zigzag identifies the original zero spectrum with the literal
localized GL zero spectrum in every stable degree. Its fixed grading fibres are
simply connected. The sufficient stable degree-one vanishing condition remains
separate from these unstable fibre calculations.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
noncomputable section
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open RankOneFractureZero SegalInterval

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS₁ eS eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (e₁ eE e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (v : 𝟙_ SSet.{1} ⟶ etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))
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

include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
  hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

local notation "B₀" => GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)

/-- The actual original zero spectrum is equivalent to the literal localized GL endpoint in any degree. -/
theorem segalOriginalStableEquiv_localizedGL (d : ℤ) :
    Nonempty ((R₀).stableHomotopyGroup d ≃+
      (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)).X.zeroGamma.nabla.stableHomotopyGroup d) := by
  have hW := (AdamsLadder.adams_main_top p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
    hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT).2.2.2.2.1
  exact zeroStableEquiv_of_weaklyEquivalent hW d

/-- The actual one-factor grading fibres of the original base have simply connected realization. -/
theorem segalOriginal_zero_fiber_simplyConnected (I : Vec 1) :
    SimplyConnectedSpace
      (SSet.toTop.obj ((RankOneFractureZero.base p E eP eS eE e₁ e₃).fiber 1 I)) := by
  have hW := (AdamsLadder.adams_main_top p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
    hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT).2.2.2.2.1
  exact (zeroFiber_simplyConnected_iff_of_weaklyEquivalent hW 1 I).mpr
    (localizedGL_zero_fiber_simplyConnected p eT₃ I)

/-- Stable degree-one vanishing on the original base is equivalent to vanishing on literal localized GL. -/
theorem segalOriginal_stable_one_subsingleton_iff_localizedGL :
    Subsingleton ((R₀).stableHomotopyGroup 1) ↔
      Subsingleton
        ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)).X.zeroGamma.nabla.stableHomotopyGroup 1) := by
  obtain ⟨e⟩ := segalOriginalStableEquiv_localizedGL p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
    hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT 1
  constructor
  · intro h
    let _ := h
    exact e.symm.injective.subsingleton
  · intro h
    let _ := h
    exact e.injective.subsingleton

/-- Literal localized stable degree-one vanishing suffices for the unchanged original Adams difference. -/
theorem segalOriginalStableDifference_one_surjective_of_localizedGL
    (hL : Subsingleton
      ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)).X.zeroGamma.nabla.stableHomotopyGroup 1)) :
    Function.Surjective (stableDifference R₀ (GammaSpace.nablaMap f₀) 1) := by
  let _ := (segalOriginal_stable_one_subsingleton_iff_localizedGL p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
    hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT).mpr hL
  intro a
  exact ⟨0, Subsingleton.elim _ _⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
