module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.RankPullback
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsEquivariantObject
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.RankInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The literal Segal base and the selected rank pullback are derived-equivalent, preserving rank

The topological Adams ladder gives a rigid weak
equivalence from `RF.obj (afsObj kapAn)` to `componentwisePLocalization p (glDiskRigidSections …)`, which induces a derived
isomorphism of zero-section spectra preserving integral rank; the row side is then identified
with `rankGammaHPullback p` in `rowRankQ`, again preserving integral rank.
-/

open CategoryTheory Limits Simplicial MonoidalCategory AlgebraicGeometry Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.Coherent

noncomputable section
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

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

include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT in
/-- The literal Segal base `R₀` and `rankGammaHPullback p` are isomorphic in `rowRankQ`,
compatibly with integral rank. -/
theorem segalSelectedRankComparison :
    ∃ e : rowRankQ.obj (GammaSpace.nabla (GradedGamma.E
          (StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.base p E eP eS eE e₁ e₃))) ≅
        rowRankQ.obj (rankGammaHPullback p : Spectrum.{1}),
      e.hom ≫ rankGammaHPullbackIntegral p =
        rowRankQ.map (zeroSpectrumIntegralRank
          (StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.base p E eP eS eE e₁ e₃)) := by
  have hTop := adams_main_top p E eP eS₁ eS eS₃ e₁ eE e₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃
    e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT
  obtain ⟨w, hw⟩ := StableAdams.SectionedFibrationClassification.CBar.rigidZeroDerivedRankWitness hTop.2.2.2.2.1
  refine ⟨w ≪≫ localizedRowRankPullbackIso p eT₃, ?_⟩
  exact (Category.assoc w.hom (localizedRowRankPullbackIso p eT₃).hom _).trans
    ((congrArg (w.hom ≫ ·) (localizedRowRankPullbackIso_integral p eT₃)).trans hw)

local notation "B₀" => StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.base p E eP eS eE e₁ e₃
local notation "ψ" => GammaSpace.nablaMap
  (GradedHom.f (StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.adams p E eP eS eE e₁ e₃))

include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT in
/-- The chosen derived identification of the literal Segal base with the selected rank pullback. -/
def segalSelectedIso :
    rowRankQ.obj (GammaSpace.nabla (GradedGamma.E B₀)) ≅
      rowRankQ.obj (rankGammaHPullback p : Spectrum.{1}) :=
  Classical.choose (segalSelectedRankComparison p E eP eS₁ eS eS₃ e₁ eE e₃ v eH₁ eH eH₃
    eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT)

theorem segalSelectedIso_integral :
    (segalSelectedIso p E eP eS₁ eS eS₃ e₁ eE e₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz
        hαS hαE hαG hpq hzR eT₁ eT₃ hzT).hom ≫ rankGammaHPullbackIntegral p =
      rowRankQ.map (zeroSpectrumIntegralRank B₀) :=
  Classical.choose_spec (segalSelectedRankComparison p E eP eS₁ eS eS₃ e₁ eE e₃ v eH₁ eH eH₃
    eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT)

/-- The actual Segal Adams arrow preserves integral rank on the literal base. -/
theorem segalAdams_integral :
    rowRankQ.map ψ ≫ rowRankQ.map (zeroSpectrumIntegralRank B₀) =
      rowRankQ.map (zeroSpectrumIntegralRank B₀) :=
  (rowRankQ.map_comp _ _).symm.trans (congrArg (fun m => rowRankQ.map m)
    (zeroSpectrumIntegralRank_natural
      (StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.adams p E eP eS eE e₁ e₃)))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
