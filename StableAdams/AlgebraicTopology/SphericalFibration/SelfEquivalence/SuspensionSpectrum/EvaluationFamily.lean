module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.SmallModelFamily
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GradedPermutativeCategory
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable {X : PtSSet.{u}}
  {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]

theorem continuous_mayLabelEvaluation {n : ℕ} {f : D → SM X n} (hf : Continuous f) :
    Continuous fun tx : D × RV X n ↦ sv (f tx.1) tx.2 := by
  let : UCompactlyGeneratedSpace.{u} (RV X n × ULift.{u} D) :=
    uCompactlyGeneratedSpace_prod_of_compact
  have h : Continuous fun xt : RV X n × ULift.{u} D ↦
      (show StableAdams.SectionedFibrationClassification.KSpace (RV X n × SM X n) from (xt.1, f xt.2.down)) :=
    StableAdams.ConnectiveComplexKTheory.ContData.continuous_toKSpace_of_cg
      (continuous_fst.prodMk (hf.comp ((continuous_uliftDown :
        Continuous (ULift.down : ULift.{u} D → D)).comp continuous_snd)))
  have hin : Continuous (fun tx : D × RV X n ↦ (tx.2, ULift.up.{u} tx.1)) :=
    continuous_snd.prodMk ((continuous_uliftUp :
      Continuous (ULift.up : D → ULift.{u} D)).comp continuous_fst)
  exact (continuous_act_seq.comp h).comp hin

def evalLabelFamily {n : ℕ} (f : C(D, SM X n)) : C(D × RV X n, RV X n) :=
  ⟨fun tx ↦ sv (f tx.1) tx.2, continuous_mayLabelEvaluation f.continuous⟩

theorem evalLabelFamily_mark {n : ℕ} (f : C(D, SM X n)) (t : D) :
    evalLabelFamily f (t, rpt X n) = rpt X n :=
  sv_base (f t)

variable (X) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

abbrev commonEvalLabelFamily {n : ℕ} (f : C(D, SM X (n + 1))) :=
  commonLabelFamily X (evalLabelFamily f)

theorem commonEvalLabelFamily_mark {n : ℕ} (f : C(D, SM X (n + 1))) (t : D) :
    commonEvalLabelFamily X f (t, rpt (smallPointed X) (n + 1)) =
      rpt (smallPointed X) (n + 1) :=
  commonLabelFamily_mark X (evalLabelFamily f) (evalLabelFamily_mark f) t

end StableAdams.EvenPicardSpectrum.MayRectification
