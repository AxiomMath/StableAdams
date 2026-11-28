module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.GradeStabilization
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.MonoidBar
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.StabilizationInjective
import StableAdams.Tactic.Extensions

@[expose] public section

/-! The actual simplicial arrows in the literal May grade sequence are monomorphisms. -/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SectionedFibrationClassification.CBar

universe u

noncomputable section

namespace StableAdams.SectionedFibrationClassification.KBar.KArrowFunctor

/-- Injectivity on objects and arrows gives a monomorphism of singular nerves. -/
theorem singNerveMap_mono_of_injective {A B : KArrowCat.{u}} (F : KArrowFunctor A B)
    (hObj : Function.Injective F.obMap) (hMor : Function.Injective F.morMap) :
    Mono F.singNerveMap := by
  have hLevel (n : ℕ) : Function.Injective (F.levelMap n) := by
    intro x y h
    have hCoords := congrArg (B.coords n) h
    apply A.coords_injective n
    exact Prod.ext
      (funext fun i => hObj (congrFun (congrArg Prod.fst hCoords) i))
      (funext fun i => hMor (congrFun (congrArg Prod.snd hCoords) i))
  rw [NatTrans.mono_iff_mono_app]
  intro Δ
  rw [CategoryTheory.mono_iff_injective]
  intro x y h
  let src := TopCat.toSSetObjEquiv (A.internalNerve.obj Δ) Δ
  let tgt := TopCat.toSSetObjEquiv (B.internalNerve.obj Δ) Δ
  apply src.injective
  apply ContinuousMap.ext
  intro t
  apply hLevel Δ.unop.len
  exact congrArg (fun z => tgt z t) h

end StableAdams.SectionedFibrationClassification.KBar.KArrowFunctor

namespace StableAdams.EvenPicardSpectrum

/-- Tensoring with the unary identity gives a monomorphism at every literal grade. -/
theorem originalMayLiteralGradeTensorMap_mono (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Mono (mayZeroSectionGammaGradeTensorMap (singularLocalTwoSphere p) k) := by
  let X := singularLocalTwoSphere p
  have hTensor : Function.Injective (selfEqTensorOneHom X k) := by
    cases k with
    | zero => exact fun _ _ _ => (subsingleton_SM_zero (X := X)).elim _ _
    | succ j =>
      obtain ⟨y, hy⟩ := originalMayUnary_exists_ne_mark p
      exact selfEqTensorOneHom_positive_injective X j y hy
  let : Mono (selfEqRankMonoidBarTensor X k).singNerveMap :=
    (selfEqRankMonoidBarTensor X k).singNerveMap_mono_of_injective
      (fun _ _ h => h)
      (by
        intro f g h
        change (f.1, selfEqTensorOneHom X k f.2) = (g.1, selfEqTensorOneHom X k g.2) at h
        exact Prod.ext (Subsingleton.elim f.1 g.1)
          (hTensor (congrArg (fun a : PUnit.{2} × SM X (k+1) => a.2) h)))
  let : Mono ((mayZeroSectionGammaRankMonoidBarIso X k).hom ≫ mayZeroSectionGammaGradeTensorMap X k) := by
    rw [← mayZeroSectionGammaRankMonoidBarIso_natural]
    infer_instance
  change Mono (mayZeroSectionGammaGradeTensorMap X k)
  rw [← (mayZeroSectionGammaRankMonoidBarIso X k).inv_hom_id_assoc (mayZeroSectionGammaGradeTensorMap X k)]
  infer_instance

end StableAdams.EvenPicardSpectrum
