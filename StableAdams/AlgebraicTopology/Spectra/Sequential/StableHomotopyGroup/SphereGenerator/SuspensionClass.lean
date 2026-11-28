module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.SphereGenerator.IteratedSuspension
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.StageClass
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.SuspensionIso
import Mathlib.CategoryTheory.Shift.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.StageClassFormula
import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.StageClassColimit
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.SphereSpectrumGenerator
open PtSSet Spectrum StableAdams.LevelToStableHomotopyGroup
  StableAdams.SequentialMappingCone.SequentialCone StableAdams.SequentialMappingCone.OrderedStableSuspension
  StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.SuspensionSpectrumHomEquiv StableAdams.FreeSequentialSpectra

theorem stageLeg_original (E : Spectrum.{u}) (q : ℤ) (k n d : ℕ)
    (hn : stableN0 q + k = n) (hd : stableS0 q + k = d)
    (h : (d : ℤ) + 2 = q + n)
    (a : Additive (HomotopyGroup (Fin (d + 2)) (|toSSet.obj (E.E n)|) (E.rb n))) :
    stageLeg E q k n d hn hd a = stageClass E q n d h a := by
  subst n d
  rw [stageClass_standard]
  rfl

theorem tailLeg_original (E : Spectrum.{u}) (n m : ℕ)
    (a : Additive (HomotopyGroup (Fin (m + 2))
      (|toSSet.obj (E.E (n + 2))|) (E.rb (n + 2)))) :
    tailLeg E n m a =
      stageClass E (orderedDegree n m) (n + 2) m (by unfold orderedDegree; omega) a :=
  stageLeg_original E _ _ _ _ _ _ _ a

theorem sphereGenerator_tail :
    sphereGenerator.{u} =
      stageClass StableAdams.FreeSequentialSpectra.sphere 0 2 0 (by decide)
        (Additive.ofMul ⟦vertexIter 2⟧) := by
  rw [sphereGenerator_original]
  unfold levelToOrdered
  rw [tailLeg_original]
  rfl

theorem circleClass_tail :
    stableHomotopyGroupMap freeCircleIso.{u}.hom 1 circleClass =
      stageClass (suspension StableAdams.FreeSequentialSpectra.sphere) 1 2 1 (by decide)
        (Additive.ofMul
          ⟦positiveSuspension StableAdams.FreeSequentialSpectra.sphere 2 (vertexIter 2)⟧) := by
  rw [circleClass_positive]
  unfold levelToOrdered
  rw [twoSusp_positive_zero, tailLeg_original]
  rfl

theorem circleClass_suspension :
    stableHomotopyGroupMap freeCircleIso.{u}.hom 1 circleClass =
      (Positive.sIso StableAdams.FreeSequentialSpectra.sphere 1).hom sphereGenerator := by
  rw [circleClass_tail, sphereGenerator_tail]
  symm
  have h := positive_forward_original StableAdams.FreeSequentialSpectra.sphere 1 2 0
    (by decide) (Additive.ofMul ⟦vertexIter.{u} 2⟧)
  change (Positive.sIso StableAdams.FreeSequentialSpectra.sphere 1).hom
      (stageClass StableAdams.FreeSequentialSpectra.sphere 0 2 0 (by decide)
        (Additive.ofMul ⟦vertexIter 2⟧)) =
    (-1 : ℤ) ^ 2 • stageClass (suspension StableAdams.FreeSequentialSpectra.sphere) 1 2 1
      (by decide) (Additive.ofMul
        (positiveSuspensionHom StableAdams.FreeSequentialSpectra.sphere 2 1 ⟦vertexIter 2⟧)) at h
  rw [positiveSuspensionHom_mk StableAdams.FreeSequentialSpectra.sphere 2 1 (vertexIter 2)] at h
  simp only [neg_one_sq, one_smul] at h
  exact h

def beta : (suspension StableAdams.FreeSequentialSpectra.sphere.{u}).stableHomotopyGroup 1 :=
  stableHomotopyGroupMap freeCircleIso.hom 1 circleClass

theorem beta_eq : beta.{u} =
    (Positive.sIso StableAdams.FreeSequentialSpectra.sphere 1).hom sphereGenerator :=
  circleClass_suspension

theorem sphereMap_trace {R : Spectrum.{u}} (f : StableAdams.FreeSequentialSpectra.sphere ⟶ R) :
    stableHomotopyGroupMap (suspensionMap f) 1 beta =
      (Positive.sIso R 1).hom (stableHomotopyGroupMap f 0 sphereGenerator) := by
  rw [beta_eq]
  exact (ConcreteCategory.congr_hom (Positive.sIso_natural f 1) sphereGenerator).symm

end StableAdams.SphereSpectrumGenerator
