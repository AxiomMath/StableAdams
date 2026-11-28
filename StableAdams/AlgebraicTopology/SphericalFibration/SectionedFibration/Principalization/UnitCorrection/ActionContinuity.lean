module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.MonoidContinuity
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Principalization
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection

theorem continuous_actP_family {n : ℕ} {Y : CWFactors.{u} n}
    {E : Rig n ⥤ TopCat.{u}} {Z : Type u} [TopologicalSpace Z]
    [UCompactlyGeneratedSpace.{u} Z] (f : Z → GK Y) (g : Z → PE Y E)
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z ↦ actP (f z) (g z) := by
  have hp : Continuous fun z : Z ↦
      (show StableAdams.SectionedFibrationClassification.KSpace (GK Y × PE Y E) from (f z, g z)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff Z (GK Y × PE Y E) _).1
      (hf.prodMk hg)
  exact Continuous.comp
    (f := fun z : Z ↦ (show StableAdams.SectionedFibrationClassification.KSpace (GK Y × PE Y E) from (f z, g z)))
    (g := fun p : StableAdams.SectionedFibrationClassification.KSpace (GK Y × PE Y E) ↦
      actP (show GK Y × PE Y E from p).1 (show GK Y × PE Y E from p).2)
    (kcont_actP (Yf := Y) (E := E)) hp

end StableAdams.PrincipalizationUnitCorrection
