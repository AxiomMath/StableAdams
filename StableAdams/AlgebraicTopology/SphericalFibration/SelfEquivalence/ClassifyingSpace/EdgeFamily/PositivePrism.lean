module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily
public import StableAdams.AlgebraicTopology.BarConstruction.TopologicalMonoid.LoopSpace.RightTranslation
public import StableAdams.AlgebraicTopology.BarConstruction.TopologicalMonoid.LoopSpace.EdgePrism
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData StableAdams.LocalizedTwoSphere.PositiveBar

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1}) (k : ℕ)
private abbrev M := SM X k
private abbrev a := selfEqRankMonoidAction X k
private abbrev μ : KContinuous₂ (fun x y : M X k => x*y) := kcont_mul_seq
private abbrev τ := positiveTransformation (M X k) (μ X k)

private theorem positive_edge (g : M X k) :
    (τ X k).levelHomotopy (𝟭 (Fin 2)) ((parameterCategory (M X k)).constString g 1) =
      ((a X k).levelHomeomorph 1).symm (PUnit.unit, fun _ => g) := by
  apply ((a X k).levelHomeomorph 1).injective
  refine Eq.trans ?_ (((a X k).levelHomeomorph 1).apply_symm_apply (PUnit.unit, fun _ : Fin 1 => g)).symm
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i
  change g * 1 = g
  exact mul_one g

theorem selfEqRankMonoidPositivePrism :
    (parameterIso (M X k)).inv ▷ Δ[1] ≫ positivePrism (M X k) (μ X k) =
      selfEqRankMonoidBarEdgeFamily X k := by
  ext K s
  apply (TopCat.toSSetObjEquiv ((a X k).actionCat.internalNerve.obj K) K).injective
  refine ContinuousMap.ext fun w => ?_
  let g := (TopCat.toSSetObjEquiv (TopCat.of (M X k)) K s.1) w
  exact congrArg ((a X k).actionCat.levelMap (SSet.stdSimplex.objEquiv s.2)) (positive_edge X k g)

open StableAdams.SectionedFibrationClassification.RigidMap StableAdams.SectionedFibrationClassification.CompCat.SelfEq

theorem selfEqRankMonoidRightMultiply_weak (g : M X k) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (rightMultiply (μ X k) g) := by
  obtain ⟨f,hf,⟨L⟩,⟨R⟩⟩ := sv_heq g
  obtain ⟨_,hf',⟨γ,hγ⟩,⟨δ,hδ⟩⟩ := inverse_pair_paths (sv_base g) hf L R
  let inv : M X k := ofMap f hf hf'
  apply rightMultiply_weak (μ X k) g inv
  · exact pathOf γ (fun z => (hγ 0 z).trans (L.apply_zero z))
      (fun z => (hγ 1 z).trans (L.apply_one z))
  · exact pathOf δ (fun z => (hδ 0 z).trans (R.apply_zero z))
      (fun z => (hδ 1 z).trans (R.apply_one z))

end StableAdams.EvenPicardSpectrum
