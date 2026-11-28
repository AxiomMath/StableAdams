module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.Stage
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.HomologyComparison
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The legs of the level-one zigzag at arbitrary telescope stages

For a stage index `k`:

* `Sk k n := barInc n ⋙ stageF k`, the stage-`k` left-leg functor on `B U(n)`;
* `Lk k n`: the framed stage `frStage k n` followed by the left leg of `𝒯fr`;
* `frTel_stage_apply`: the right leg `frTelMap` sends a stage-`k` framed simplex of `W_n` into the
  stage `stgT k` of the telescope, over its image in `G∞(n)`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.ConnectiveComplexKTheory
  StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv StableAdams.ConnectiveComplexKTheory.Graded StableAdams.PolarDeformationRetraction

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.FrSum

/-- The stage-`k` left-leg functor on `B U(n)`. -/
abbrev Sk (k n : ℕ) : StableAdams.SectionedFibrationClassification.ContArrowFunctor (BarU n) sContPermCat.toContArrowCat :=
  (barInc n).comp (stageF k)

/-- The left leg after the stage-`k` framed functor. -/
abbrev Lk (k n : ℕ) : StableAdams.SectionedFibrationClassification.ContArrowFunctor (frameAction n).actionCat sContPermCat.toContArrowCat :=
  (frStage k n).comp (frForget.comp telValF)

/-- **The telescope image of a stage-`k` framed simplex.** -/
theorem frTel_stage_apply (k : ℕ) {n p : ℕ} (e : (frameAction n).actionCat.singNerve _⦋p⦌) (t : Simp p) :
    (TopCat.of Tel).toSSetObjEquivSet _ (frTelMap.app _ ((frStage k n).singNerveMap.app _ e)) t =
      stgT k ⟨n, qInf (x0 e t)⟩ := by
  have h := congrArg (fun f => (TopCat.of Tel).toSSetObjEquivSet _ (f.app _ (⟨n, e⟩ : WSig.obj _)) t) (frStageSig_tel k)
  exact h

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [UCompactlyGeneratedSpace.{0} X]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.FrSum
