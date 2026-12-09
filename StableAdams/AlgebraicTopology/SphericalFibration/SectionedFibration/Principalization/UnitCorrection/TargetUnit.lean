module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.StoredUnit
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.SelfEquivalenceTuple
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.SourceSupport
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.BlockQuotientDescent StableAdams.SectionedSmashFibration
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection

variable (X : SmashPow.PtSSet.{u}) {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)

include X in
theorem blockMu_eq_output (s : Fin n) :
    InversePair.mu (mayGrade I) (StableAdams.SectionedSmashFibration.blockSubset d.toFun s.succ) =
      (MonoidGamma.push d I).val s.succ :=
  (blockSum_eq_mu X d.toFun (mayGrade I) s.succ d.map_zero
    (Fin.succ_ne_zero s)).symm.trans
    (MonoidGamma.push_apply_ne d I (Fin.succ_ne_zero s)).symm

def outputUnit (s : Fin n) (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I)) :
    UnitsP (SM X ((MonoidGamma.push d I).val s.succ)) :=
  blockMu_eq_output X d I s ▸
    storedUnit (selfEqFixedSmash X) (mayGrade I)
      (StableAdams.SectionedSmashFibration.blockSubset d.toFun s.succ) h

theorem continuous_outputUnit (s : Fin n) : Continuous (outputUnit X d I s) :=
  (InversePair.continuous_castU (P := selfEqFixedSmash X) (blockMu_eq_output X d I s)).comp
    (continuous_storedUnit (selfEqFixedSmash X) (mayGrade I) _)

theorem continuous_outputUnit_inv (s : Fin n) :
    Continuous fun h ↦ (outputUnit X d I s h)⁻¹ :=
  (continuous_inv_unitsP _).comp (continuous_outputUnit X d I s)

theorem castUnit_act {i j : ℕ} (e : i = j) (g : UnitsP (SM X i)) (x : RV X i) :
    sv (e ▸ g : UnitsP (SM X j)).val (GradeTree.rankCast X e x) =
      GradeTree.rankCast X e (sv g.val x) := by
  subst j
  rfl

def correction (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I)) :
    GK (factors X (MonoidGamma.push d I)) :=
  tupleGK (factors X (MonoidGamma.push d I)) fun s ↦ (outputUnit X d I s h).val

def correctionInv (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I)) :
    GK (factors X (MonoidGamma.push d I)) :=
  tupleGK (factors X (MonoidGamma.push d I)) fun s ↦ ((outputUnit X d I s h)⁻¹).val

theorem correction_apply (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I))
    (s : Fin n) (y : RV X ((MonoidGamma.push d I).val s.succ)) :
    gt (correction X d I h) s y = sv (outputUnit X d I s h).val y := rfl

theorem correctionInv_apply (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I))
    (s : Fin n) (y : RV X ((MonoidGamma.push d I).val s.succ)) :
    gt (correctionInv X d I h) s y = sv ((outputUnit X d I s h)⁻¹).val y := rfl

theorem continuous_correctionInv :
    Continuous fun h : StableAdams.SectionedFibrationClassification.KSpace
      (HigherUnits (selfEqFixedSmash X) 0 (mayGrade I)) ↦ correctionInv X d I h := by
  have hc : Continuous fun h : StableAdams.SectionedFibrationClassification.KSpace
      (HigherUnits (selfEqFixedSmash X) 0 (mayGrade I)) ↦
      (fun s : Fin n ↦ ((outputUnit X d I s h)⁻¹).val) :=
    continuous_pi fun s ↦ continuous_val_unitsP.comp
      ((continuous_outputUnit_inv X d I s).comp continuous_kspace_val)
  have ht : Continuous fun h : StableAdams.SectionedFibrationClassification.KSpace
      (HigherUnits (selfEqFixedSmash X) 0 (mayGrade I)) ↦
      (show StableAdams.SectionedFibrationClassification.KSpace (∀ s : Fin n,
        SM X ((MonoidGamma.push d I).val s.succ)) from
        fun s ↦ ((outputUnit X d I s h)⁻¹).val) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _
      (∀ s : Fin n, SM X ((MonoidGamma.push d I).val s.succ)) _).1 hc
  exact (continuous_tupleGK (factors X (MonoidGamma.push d I))).comp ht

theorem unit_action_cancel {Y : Type u} [TopologicalSpace Y] {y₀ : Y}
    (g : UnitsP (SEq y₀)) (y : Y) :
    sv (g⁻¹).val (sv g.val y) = y :=
  (sv_mul g.val (g⁻¹).val y).symm.trans
    (congrArg (fun f : SEq y₀ ↦ sv f y) (Units.mul_inv (show (SEq y₀)ˣ from g)))

theorem unit_inverse_action_cancel {Y : Type u} [TopologicalSpace Y] {y₀ : Y}
    (g : UnitsP (SEq y₀)) (y : Y) :
    sv g.val (sv (g⁻¹).val y) = y :=
  (sv_mul (g⁻¹).val g.val y).symm.trans
    (congrArg (fun f : SEq y₀ ↦ sv f y) (Units.inv_mul (show (SEq y₀)ˣ from g)))

theorem correction_cancel (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I))
    (S : RS n) (x : Fobj (factors X (MonoidGamma.push d I)) S) :
    actF (actF x (correction X d I h)) (correctionInv X d I h) = x := by
  funext j
  change sv ((outputUnit X d I j.val h)⁻¹).val
    (sv (outputUnit X d I j.val h).val (x j)) = x j
  exact unit_action_cancel _ _

theorem correctionInv_cancel (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I))
    (S : RS n) (x : Fobj (factors X (MonoidGamma.push d I)) S) :
    actF (actF x (correctionInv X d I h)) (correction X d I h) = x := by
  funext j
  change sv (outputUnit X d I j.val h).val
    (sv ((outputUnit X d I j.val h)⁻¹).val (x j)) = x j
  exact unit_inverse_action_cancel _ _

end StableAdams.PrincipalizationUnitCorrection
