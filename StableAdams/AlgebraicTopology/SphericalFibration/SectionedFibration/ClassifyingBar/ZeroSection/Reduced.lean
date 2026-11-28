module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.GradeSum
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.Functor
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Basic
import StableAdams.AlgebraicTopology.GammaSpace.May.KSpaceSingularNerve
import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.HigherSupportInversion
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.ForwardMay
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.BlockQuotientDescent StableAdams.SectionedSmashFibration
open StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

noncomputable section

set_option autoImplicit false

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

private theorem subsingletonPiOfEmpty {ι : Type} [IsEmpty ι] (F : ι → Type u) :
    Subsingleton (∀ i, F i) :=
  ⟨fun _ _ ↦ funext fun i ↦ isEmptyElim i⟩

private theorem coefficient_subsingleton {n : ℕ} (Yf : CWFactors.{u} n)
    (E : Rig n ⥤ TopCat.{u}) (hE : ∀ S, Subsingleton (E.obj S)) :
    Subsingleton (PE Yf E) := by
  refine ⟨fun a b ↦ WithGeneratedByTopology.equiv.injective (Subtype.ext (Subtype.ext ?_))⟩
  funext S
  apply (homEquivContinuousMap (A := Fobj Yf S) (Z := E.obj S)).injective
  exact ContinuousMap.ext fun _ ↦ (hE S).elim _ _

private theorem zero_support_eq_full (S : RS 0) : S = fullRS 0 := by
  apply RigidSubset.ext
  ext i
  rw [Fin.fin_one_eq_zero i]
  exact ⟨fun _ ↦ (fullRS 0).base_mem, fun _ ↦ S.base_mem⟩

private theorem realizedSection_zero_subsingleton (W : RigSObj.{u}) (S : RS 0) :
    Subsingleton ((sections W.X 0 vec00).obj S) := by
  rw [zero_support_eq_full S]
  change Subsingleton (SSet.toTop.obj ((W.X.sec 0 vec00).obj (fullRS 0)))
  exact StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.real_sub _
    (PtDiag.Unit.subsingleton_o0 W) (PtDiag.Unit.pt0 W)

/-- The actual corrected rigid bar at arity zero has subsingleton object and arrow spaces. -/
theorem correctedZeroRigidBar_subsingleton (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) :
    Subsingleton (rigidBar (RF.obj A) X vec00 (zeroRS 0)).Ob ∧
      Subsingleton (rigidBar (RF.obj A) X vec00 (zeroRS 0)).Mor := by
  let P := selfEqFixedSmash X
  let I := StableAdams.PrincipalizationUnitCorrection.mayGrade vec00
  letI : IsEmpty {t : Fin 1 // t ≠ 0} := ⟨fun t ↦ t.2 (Fin.fin_one_eq_zero t.1)⟩
  letI : IsEmpty (SIdx (zeroRS 0)) := ⟨fun t ↦ isEmptyElim t.1⟩
  letI : IsEmpty (Higher (Fin 1) 0) := higher_isEmpty (a₀ := (0 : Fin 1)) (by decide)
  letI : Subsingleton (VS P I (zeroRS 0)) := subsingletonPiOfEmpty _
  letI : Subsingleton (HCoord P I) := subsingletonPiOfEmpty _
  letI : Subsingleton (∀ t : {t : Fin 1 // t ≠ 0}, P.M (I t.1)) :=
    subsingletonPiOfEmpty _
  letI : Subsingleton (PE (factors X vec00) (sections (RF.obj A).X 0 vec00)) :=
    coefficient_subsingleton _ _ (realizedSection_zero_subsingleton (RF.obj A))
  have hOb : Subsingleton (RigidObCoord P I (zeroRS 0)) :=
    inferInstanceAs (Subsingleton (VS P I (zeroRS 0) × HCoord P I))
  have hMor : Subsingleton (LabCoordT P I) :=
    inferInstanceAs (Subsingleton ((∀ t : {t : Fin 1 // t ≠ 0}, P.M (I t.1)) × HCoord P I))
  letI := hOb
  letI := hMor
  constructor
  · change Subsingleton (RigidObCoord P I (zeroRS 0) ×
      PE (factors X vec00) (sections (RF.obj A).X 0 vec00))
    infer_instance
  · change Subsingleton (RigidObCoord P I (zeroRS 0) ×
      (LabCoordT P I × PE (factors X vec00) (sections (RF.obj A).X 0 vec00)))
    infer_instance

theorem correctedZeroRigidBar_nerve_subsingleton (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (I : Vec 0) (K : SimplexCategoryᵒᵖ) :
    Subsingleton ((rigidBar (RF.obj A) X I (zeroRS 0)).singNerve.obj K) := by
  have hI : I = vec00 := Subsingleton.elim _ _
  subst I
  obtain ⟨hOb, hMor⟩ := correctedZeroRigidBar_subsingleton A X
  letI := hOb
  letI := hMor
  exact StableAdams.ConnectiveComplexKTheory.MayGamma.subsingleton_singNerve _ K

theorem zeroRigidBarGradeSum_zero_subsingleton (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (K : SimplexCategoryᵒᵖ) : Subsingleton ((zeroRigidBarGradeSum (RF.obj A) X 0).obj K) := by
  change Subsingleton (Σ I : Vec 0, (rigidBar (RF.obj A) X I (zeroRS 0)).singNerve.obj K)
  refine ⟨fun ⟨I, x⟩ ⟨J, y⟩ ↦ ?_⟩
  have h : I = J := Subsingleton.elim _ _
  subst J
  exact congrArg (Sigma.mk I) ((correctedZeroRigidBar_nerve_subsingleton A X I K).elim x y)

end StableAdams.SectionedFibrationClassification.CBar
