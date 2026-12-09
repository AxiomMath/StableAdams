module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.ShrinkSmashPower
import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.RealizedMultiplication
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u v

variable (X : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj X).obj U)]

variable {D : Type v} [TopologicalSpace D] {i j k l : ℕ}

def commonLabelFamily (F : C(D × RV X (i + 1), RV X (j + 1))) :
    C(D × RV (smallPointed X) (i + 1), RV (smallPointed X) (j + 1)) :=
  (show C(RV X (j + 1), RV (smallPointed X) (j + 1)) from
    ⟨_, (smallPowerTensorHomeo X j).continuous⟩).comp
    (F.comp ⟨_, continuous_fst.prodMk ((smallPowerTensorHomeo X i).symm.continuous.comp
      continuous_snd)⟩)

theorem commonLabelFamily_read (F : C(D × RV X (i + 1), RV X (j + 1)))
    (t : D) (x : RV X (i + 1)) :
    commonLabelFamily X F (t, smallPowerTensorHomeo X i x) =
      smallPowerTensorHomeo X j (F (t, x)) := by
  change smallPowerTensorHomeo X j
    (F (t, (smallPowerTensorHomeo X i).symm (smallPowerTensorHomeo X i x))) = _
  rw [Homeomorph.symm_apply_apply]

theorem commonLabelFamily_mark (F : C(D × RV X (i + 1), RV X (j + 1)))
    (hF : ∀ t, F (t, rpt X (i + 1)) = rpt X (j + 1)) (t : D) :
    commonLabelFamily X F (t, rpt (smallPointed X) (i + 1)) =
      rpt (smallPointed X) (j + 1) := by
  rw [← smallPowerTensorHomeo_point X i, commonLabelFamily_read, hF,
    smallPowerTensorHomeo_point]

end StableAdams.EvenPicardSpectrum.MayRectification
