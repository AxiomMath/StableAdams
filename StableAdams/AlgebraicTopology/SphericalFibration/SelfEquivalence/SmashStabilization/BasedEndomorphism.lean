module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.Degree.UnitDegree
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.StabilizationHom
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower StableAdams.EvenPicardSpectrum

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev a := rpt (X p) (m+1)

/-- Right smash with the identity on all based endomorphisms of a positive-rank stage. -/
def originalMayPositiveSmashEndMap (f : PtMapSet (a p m) (a p m)) :
    PtMapSet (a p (m+1)) (a p (m+1)) := by
  let e := eP (X p) m 0
  let g := smC f.1 (ContinuousMap.id (RV (X p) 1)) f.2 (show ContinuousMap.id _ (rpt (X p) 1) = _ from rfl)
  refine ⟨⟨fun z => e.symm (g (e z)), e.symm.continuous.comp (g.continuous.comp e.continuous)⟩, ?_⟩
  change e.symm (g (e (a p (m+1)))) = _
  rw [show e (a p (m+1)) = _ from eP_rpt m 0]
  exact e.symm_apply_eq.mpr (smMap_base f.1 (ContinuousMap.id (RV (X p) 1)) f.2 (show ContinuousMap.id _ (rpt (X p) 1) = _ from rfl) |>.trans (eP_rpt m 0).symm)

theorem originalMayPositiveSmashEndMap_label (f : SM (X p) (m+1)) :
    originalMayPositiveSmashEndMap p m (originalMayPositiveLabelMap p m f) =
      originalMayPositiveLabelMap p (m+1) (selfEqTensorOneHom (X p) (m+1) f) := rfl

/-- Right smash descends through based homotopy relative to the selected pole. -/
def originalMayPositiveSmashEnd (c : StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree.PtEnd (a p m)) :
    StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree.PtEnd (a p (m+1)) :=
  Quotient.map (originalMayPositiveSmashEndMap p m) (by
    rintro f g ⟨F⟩
    let idB := ContinuousMap.id (RV (X p) 1)
    have hb : idB (rpt (X p) 1) = rpt (X p) 1 := rfl
    let K := smHomotopy F (ContinuousMap.HomotopyRel.refl idB {rpt (X p) 1}) f.2 hb g.2 hb
    let e := eP (X p) m 0
    have h := StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree.homotopicRel_precomp
      (show ContinuousMap.HomotopicRel _ _ _ from ⟨K⟩) ⟨e, e.continuous⟩ (eP_rpt m 0)
    exact h.comp_continuousMap ⟨e.symm, e.symm.continuous⟩) c

end StableAdams.SectionedFibrationClassification.CBar
