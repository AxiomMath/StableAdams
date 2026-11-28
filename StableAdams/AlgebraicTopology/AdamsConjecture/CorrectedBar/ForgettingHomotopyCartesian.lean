module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.SourceSupport
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.CoordinateAction
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashTensor
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.NaturalTransformationSpace
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The factors of the actual coordinate action

The actual coordinate action `coordinateAction P I` on `V_I × H_I^±` is factorwise:
`(v, h) · (g, k) = (v g, h k)`.

* `FibV`, `HighU`: the fibre factor `V_I = ∏_{t ≠ 0} V(I t)` and the higher factor `H_I^±`, with
  the basepoint `fibPt` and the unit `highOne`;
* `higherAct`: the labels `M^I × H_I^±` act on the higher factor `H_I^±` by right multiplication
  with their higher coordinate (`continuous_higherAct`);
* `isPtdHE_coord`: for the self-equivalence data of `X`, one coordinate of a label acts by a based
  homotopy self-equivalence;
* `coefToPt`: forgetting the actual coefficient, `P_I → *`.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

section Generic

variable (P : FixedSmashData.{u}) {A : Type} [DecidableEq A] [LinearOrder A] {a₀ : A} (I : NatGrade A a₀)

/-- The fibre factor `V_I`. -/
abbrev FibV : Type u := ∀ s : {t : A // t ≠ a₀}, P.V (I s)

/-- The higher factor `H_I^±`. -/
abbrev HighU : Type u := ∀ T : Higher A a₀, UnitsP (P.M (mu I T.1))

/-- The basepoint of the fibre factor. -/
def fibPt : FibV P I := fun _ => P.pt _

/-- The unit of the higher factor. -/
def highOne : HighU P I := fun _ => 1

theorem continuous_higherAct :
    Continuous fun p : KSpace (HighU P I × LabCoordT P I) =>
      (fun T => (show HighU P I × LabCoordT P I from p).1 T * (show HighU P I × LabCoordT P I from p).2.2 T :
        HighU P I) := by
  have h0 : Continuous fun p : KSpace (HighU P I × LabCoordT P I) =>
      ((fibPt P I, (show HighU P I × LabCoordT P I from p).1), (show HighU P I × LabCoordT P I from p).2) :=
    (continuous_const.prodMk (continuous_fst.comp continuous_kspace_val)).prodMk
      (continuous_snd.comp continuous_kspace_val)
  have h1 := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (HighU P I × LabCoordT P I))
    (ObCoordT P I × LabCoordT P I) _).1 h0
  have h2 := (coordinateAction P I).continuous_act
  have h3 := h2.comp h1
  exact continuous_snd.comp h3

/-- **The labels act on the higher factor** by right multiplication with their higher coordinate. -/
def higherAct : KRightAction (HighU P I) (LabCoordT P I) where
  act h l := fun T => h T * l.2 T
  act_one h := congrArg Prod.snd ((coordinateAction P I).act_one (fibPt P I, h))
  act_mul h l l' := congrArg Prod.snd ((coordinateAction P I).act_mul (fibPt P I, h) l l')
  continuous_mul := (coordinateAction P I).continuous_mul
  continuous_act := continuous_higherAct P I

end Generic

section SelfEq

variable (X : SmashPow.PtSSet.{u}) {A : Type} [DecidableEq A] [LinearOrder A] {a₀ : A}
  (I : NatGrade A a₀)

/-- One coordinate of a label acts by a based homotopy self-equivalence. -/
theorem isPtdHE_coord (i : ℕ) (g : SEq (rpt X i)) :
    IsPtdHE (⟨sv g, continuous_sv g⟩ : C(RV X i, RV X i)) (rpt X i) (rpt X i) :=
  ⟨sv_base g, sv_heq g⟩

end SelfEq

section Actual

variable (X : SmashPow.PtSSet.{u}) {m : ℕ} (I : Vec m) (A : RigSObj.{u})

/-- Forgetting the actual coefficient `P_I → *`. -/
def coefToPt : C(PE (factors X I) (sections A.X m I), PUnit.{u + 1}) := ⟨fun _ => PUnit.unit, continuous_const⟩

end Actual

end StableAdams.SectionedFibrationClassification.CBar
