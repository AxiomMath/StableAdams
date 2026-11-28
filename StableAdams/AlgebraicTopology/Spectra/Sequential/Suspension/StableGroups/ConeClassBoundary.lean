module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.IteratedStageBoundary
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.Cube
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.RelativeConeCube
import Mathlib.CategoryTheory.Shift.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.ConeExpansion
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Set Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension

open SequentialCone StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.MV StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

variable (E : Spectrum.{u}) (n t : ℕ)

theorem conePairMap_eq_eS : conePairMap E n =
    eS (inclusion E) (inclusion E) (right E) (left E)
      (doubleCone_isPushout E).w n 0 :=
  BasedPairMap.ext rfl

def coneAbsoluteClass (a : Ω^ (Fin (t + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    triObj (doubleCone E) n (t + 1) 0 := Additive.ofMul ⟦doubleConeCube E n a⟧

def coneRelativeClass (a : Ω^ (Fin (t + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    relStage (inclusion E) n t 0 := Additive.ofMul ⟦relativeConeCube E n a⟧

theorem coneClass_witness (a : Ω^ (Fin (t + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    relStageJ (right E) n t 0 (coneAbsoluteClass E n t a) =
      relStageE (inclusion E) (inclusion E) (right E) (left E)
        (doubleCone_isPushout E).w n t 0 (coneRelativeClass E n t a) := by
  have h := congrArg Additive.ofMul (doubleCone_relative_class E n a)
  rw [conePairMap_eq_eS] at h
  exact h

theorem coneClass_boundary (a : Ω^ (Fin (t + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    relStageBoundary (inclusion E) n t 0 (coneRelativeClass E n t a) =
      (Additive.ofMul ⟦a⟧ : triObj E n t 0) := by
  apply (φA (inclusion E) n 0 (t + 1)).injective
  change (φA (inclusion E) n 0 (t + 1)) ((φA (inclusion E) n 0 (t + 1)).symm
    (Additive.ofMul ⟦RelHomotopyGroup.bdGen (relativeConeCube E n a)⟧)) = _
  rw [AddEquiv.apply_symm_apply, relativeConeCube_boundary]
  rfl

theorem cone_corrected_boundary (a : Ω^ (Fin (t + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n))
    (k : ℕ) (hk : 3 ≤ k) (ht : t + k + 4 < 2 * k - 2) :
    deltaC (inclusion E) (inclusion E) (right E) (left E)
      (StablePushoutMayerVietoris.isPushout_level (doubleCone_isPushout E).flip)
      (doubleCone_isPushout E).w n (t + k) k hk ht
        (higherStageIter (doubleCone E) n t (coneAbsoluteClass E n t a) k) =
      (-1 : ℤ) ^ n • absStageIter E n t (Additive.ofMul ⟦a⟧) k := by
  rw [deltaC_iter (inclusion E) (inclusion E) (right E) (left E)
    (doubleCone_isPushout E).w (StablePushoutMayerVietoris.isPushout_level (doubleCone_isPushout E).flip)
    n t (coneAbsoluteClass E n t a) (coneRelativeClass E n t a)
    (coneClass_witness E n t a), coneClass_boundary]

end StableAdams.SequentialMappingCone.OrderedStableSuspension
