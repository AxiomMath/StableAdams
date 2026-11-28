module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.Stage
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.BGLHomology
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The framed stages `∐ W_n → B_sing 𝒯fr`

* **`frStageSig k : ∐ W_n → B_sing 𝒯fr`**: the framed stages `frStage k n`, summed over `n`;
* **`frStageSig_forget`**: `frStageSig k ≫ B_sing(𝒯fr → 𝒯) = leftSig ≫ sigmaU ≫ B_sing(stageT k)`;
* **`frStageSig_tel`**: `frStageSig k ≫ frTelMap = rightM ≫ Sing(stgT k)`.
-/

noncomputable section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded StableAdams.PolarDeformationRetraction StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

/-- **The framed stages at stage `k`, summed over the rank.** -/
def frStageSig (k : ℕ) : WSig ⟶ frCat.singNerve where
  app K := TypeCat.ofHom fun p => (frStage k p.1).singNerveMap.app K p.2
  naturality K L θ := by
    ext ⟨n, x⟩
    exact (NatTrans.naturality_apply (frStage k n).singNerveMap θ x).symm

theorem frStageSig_forget (k : ℕ) :
    frStageSig k ≫ frForget.singNerveMap = leftSig ≫ sigmaU ≫ (stageT k).singNerveMap := by
  ext K ⟨n, x⟩
  have h := congrArg (fun Φ => (ContArrowFunctor.singNerveMap Φ).app K x) (frStage_forget k n)
  simp only [ContArrowFunctor.singNerveMap_comp, NatTrans.comp_app] at h
  exact h

theorem stgGC_eq (k n : ℕ) : stgGC k n = (stgTCs k).comp (ContinuousMap.sigmaMk (X := fun i => Ginf i) n) := by
  ext P
  change stgT (0 + k) ⟨n, P⟩ = stgT k ⟨n, P⟩
  rw [Nat.zero_add]

theorem frStageSig_tel (k : ℕ) :
    frStageSig k ≫ frTelMap = rightM ≫ TopCat.toSSet.map (TopCat.ofHom (stgTCs k)) := by
  ext K ⟨n, x⟩
  have h := congrArg (fun Φ => (ContArrowFunctor.singNerveMap Φ ≫ (idSingIso (Y := Tel)).hom).app K x)
    (frStage_tel k n)
  simp only [ContArrowFunctor.singNerveMap_comp, Category.assoc, idSingIso_natural] at h
  rw [stgGC_eq] at h
  refine h.trans ?_
  apply (TopCat.toSSetObjEquiv (TopCat.of Tel) K).injective
  exact ContinuousMap.ext fun t => rfl

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
