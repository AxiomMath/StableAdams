module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.SectionVertex
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.ZeroGrade
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberModelPositiveGrade
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.PointedFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.Special
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FibrantReplacement
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory MonoidalCategory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib
open StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.SectionedFibrationInvariance

set_option backward.isDefEq.respectTransparency false

noncomputable section
set_option quotPrecheck false
universe u

namespace StableAdams.SectionedFibrationClassification.CBar

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

open StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

local notation "Bpre" => AFS.afsObj (kapAn p E eP eS eE e₁ e₃)
local notation "R₁" => Constr.RF.obj Bpre
local notation "L" => componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)


open StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU StableAdams.ArithmeticFractureSquare.FdCoord

private theorem plRowZeroFibType {n : ℕ} (I : Vec n) (hI : I = zv (FinPt.of n))
    (S : RS n) (F : TopCat.{1}) [Unique F] :
    FibType L n I (retr0 S) F := by
  let L₀ := glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃
  have point (T : RS n) := lsub_componentwisePLocalization_sec p L₀ I T (lsub_glDiskRigidSections_zero eT₃ I hI T)
    (glDiskRigidSections_top_vtx eT₃ n I T)
  let singleton (T : RS n) : Subsingleton (SSet.toTop.obj (((L).X.sec n I).obj T)) :=
    AFS.real_sub _ (point T).1 (point T).2.some
  letI := singleton S
  letI := singleton (zeroRS n)
  intro b
  let π := realR L n I (retr0 S)
  let x := StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.vertex (point S).2.some
  haveI : Subsingleton (mappingPath π) := by
    unfold mappingPath
    infer_instance
  letI : Unique (fiber (endpointMap π) b) :=
    { default := ⟨mappingPathConst π x, Subsingleton.elim _ _⟩
      uniq := fun _ ↦ Subsingleton.elim _ _ }
  exact TopWE.of_homeo (Homeomorph.homeomorphOfUnique _ _)

/-- Rank zero of the actual RF source is pointed weakly equivalent to the prescribed marked model. -/
theorem original_literal_rf_hasFibreModel_zero {X : SmashPow.PtSSet.{1}}
    (hLadder : RigSObj.WeaklyEquivalent Bpre L) {n : ℕ} (I : Vec n)
    (hI : I = zv (FinPt.of n)) : HasFibreModel (R₁).X n I X := by
  intro S b
  let Y := realizedFactors X (fun i : Fin n ↦ I.val i.succ)
  let F := TopCat.of (Fobj Y S)
  haveI : ∀ i : Crd S, Subsingleton (Y.Y i.val) := fun i ↦
    realizedFactors_zero X _ i.val (by subst I; rfl)
  haveI : Subsingleton F := by
    change Subsingleton (Fobj Y S)
    exact ⟨fun a b ↦ funext fun _ ↦ Subsingleton.elim _ _⟩
  letI : Unique F := { default := ptF Y S, uniq := fun _ ↦ Subsingleton.elim _ _ }
  have hW : RigSObj.WeaklyEquivalent R₁ L :=
    .trans _ _ _ (.symm _ _ (.rel _ _ ⟨Constr.ηR.app Bpre, Constr.isEquiv_ηR Bpre⟩)) hLadder
  have hF := (fibType_transfer hW n I (retr0 S) F).2 (plRowZeroFibType p eT₃ I hI S F)
  have hp := RF_projection_kan Bpre n I S
  exact .trans _ _ _ (original_strict_to_markedHofib R₁ n I S b hp)
    (original_marked_of_topWE (hF b) inferInstance _ (ptF Y S))

/-- Combine the literal rank-zero and positive-grade model fields for the fixed strict sphere. -/
theorem original_literal_rf_concrete_isSectioned
    (hLadder : RigSObj.WeaklyEquivalent Bpre L) : IsSectioned (singularLocalTwoSphere p) R₁ := by
  apply original_literal_rf_isSectioned_of_marked_model p E eP eS eE e₁ e₃ eT₃ hLadder
  intro n I
  by_cases hI : I = zv (FinPt.of n)
  · exact original_literal_rf_hasFibreModel_zero p E eP eS eE e₁ e₃ eT₃ hLadder I hI
  · exact original_literal_rf_concrete_hasFibreModel_pos p E eP eS eE e₁ e₃ eT₃ hLadder I hI

end StableAdams.SectionedFibrationClassification.CBar
