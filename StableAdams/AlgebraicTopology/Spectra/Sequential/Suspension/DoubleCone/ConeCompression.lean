module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.RelativeConeCube
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.Cube
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.ConeBaseInclusion
import StableAdams.Topology.Homotopy.Cube.UnitInterval
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension

open SequentialCone PtSSet StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup

variable (E : Spectrum.{u}) (n : ℕ)

def shrinkRightCoordinate (v : I) (a : |toSSet.obj (E.E n)|) (t : I) :
    |toSSet.obj ((doubleCone E).E n)| :=
  if (t : ℝ) ≤ 1 / 2 then
    (Spectrum.realMap (left E) n).f (coneChart E n a (leftClock t))
  else (Spectrum.realMap (right E) n).f (coneChart E n a (unitInterval.symm v * rightClock t))

theorem continuous_shrinkRightCoordinate_comp {Z : Type} [TopologicalSpace Z] [SequentialSpace Z]
    {v : Z → I} {a : Z → |toSSet.obj (E.E n)|} {t : Z → I}
    (hv : Continuous v) (ha : Continuous a) (ht : Continuous t) :
    Continuous fun z ↦ shrinkRightCoordinate E n (v z) (a z) (t z) := by
  apply Continuous.if_le
  · exact (Spectrum.realMap (left E) n).f.continuous.comp
      (continuous_coneChart_comp E n ha (continuous_leftClock.comp ht))
  · exact (Spectrum.realMap (right E) n).f.continuous.comp
      (continuous_coneChart_comp E n ha
        ((unitInterval.continuous_symm.comp hv).mul (continuous_rightClock.comp ht)))
  · exact continuous_subtype_val.comp ht
  · exact continuous_const
  · intro z hz
    rw [leftClock_of_half hz, rightClock_of_half hz, mul_zero]
    exact doubleCone_seam E n (a z)

@[simp] theorem shrinkRightCoordinate_zero (a : |toSSet.obj (E.E n)|) (t : I) :
    shrinkRightCoordinate E n 0 a t = doubleConeCoordinate E n a t := by
  simp only [shrinkRightCoordinate, unitInterval.symm_zero, one_mul, doubleConeCoordinate]

@[simp] theorem shrinkRightCoordinate_one (a : |toSSet.obj (E.E n)|) (t : I) :
    shrinkRightCoordinate E n 1 a t =
      (Spectrum.realMap (left E) n).f (coneChart E n a (leftClock t)) := by
  simp only [shrinkRightCoordinate, unitInterval.symm_one, zero_mul]
  split_ifs with ht
  · rfl
  · have h0 : leftClock t = 0 := by
      apply Subtype.ext
      rw [leftClock_coe, max_eq_left (by linarith [not_le.mp ht])]
      rfl
    rw [h0]
    exact (doubleCone_seam E n a).symm

@[simp] theorem shrinkRightCoordinate_base (v t : I) :
    shrinkRightCoordinate E n v (E.rb n) t = (doubleCone E).rb n := by
  unfold shrinkRightCoordinate
  split_ifs <;> rw [coneChart_base]
  · exact (Spectrum.realMap (left E) n).map_pt
  · exact (Spectrum.realMap (right E) n).map_pt

@[simp] theorem shrinkRightCoordinate_start (v : I) (a : |toSSet.obj (E.E n)|) :
    shrinkRightCoordinate E n v a 0 = (doubleCone E).rb n := by
  rw [shrinkRightCoordinate, ite_eq_left (by norm_num), leftClock_zero, coneChart_one]
  exact (Spectrum.realMap (left E) n).map_pt

theorem shrinkRightCoordinate_finish (v : I) (a : |toSSet.obj (E.E n)|) :
    shrinkRightCoordinate E n v a 1 ∈ rightRange E n := by
  rw [shrinkRightCoordinate, ite_eq_right (by norm_num)]
  exact ⟨_, rfl⟩

def compressedConeCube {d : ℕ} (a : Ω^ (Fin d) (|toSSet.obj (E.E n)|) (E.rb n)) :
    RelGenLoop (d + 1) (|toSSet.obj ((doubleCone E).E n)|) (rightRange E n) (rightBase E n) :=
  ⟨⟨fun y ↦ shrinkRightCoordinate E n 1 (a (Fin.init y)) (y (Fin.last d)),
    continuous_shrinkRightCoordinate_comp E n continuous_const
      (a.1.continuous.comp (continuous_pi fun i ↦ continuous_apply i.castSucc))
      (continuous_apply _)⟩,
    (TriangularSuspensionDiagram.relCube_mem_iff_prod _).2 (by
      refine ⟨?_, ?_, ?_⟩
      · intro x
        rw [TriangularSuspensionDiagram.toProd_apply]
        change shrinkRightCoordinate E n 1
          (a (Fin.init (Fin.snoc (α := fun _ ↦ I) x 1)))
          (Fin.snoc (α := fun _ ↦ I) x 1 (Fin.last d)) ∈ rightRange E n
        rw [Fin.init_snoc, Fin.snoc_last]
        exact shrinkRightCoordinate_finish E n _ _
      · intro x hx t
        rw [TriangularSuspensionDiagram.toProd_apply]
        change shrinkRightCoordinate E n 1
          (a (Fin.init (Fin.snoc (α := fun _ ↦ I) x t)))
          (Fin.snoc (α := fun _ ↦ I) x t (Fin.last d)) = _
        rw [Fin.init_snoc]
        exact (congrArg (fun z ↦ shrinkRightCoordinate E n 1 z _)
          (show a x = E.rb n from a.2 x hx)).trans (shrinkRightCoordinate_base E n _ _)
      · intro x
        rw [TriangularSuspensionDiagram.toProd_apply]
        change shrinkRightCoordinate E n 1
          (a (Fin.init (Fin.snoc (α := fun _ ↦ I) x 0)))
          (Fin.snoc (α := fun _ ↦ I) x 0 (Fin.last d)) = _
        rw [Fin.snoc_last]
        exact shrinkRightCoordinate_start E n _ _)⟩

theorem shrinkRight_homotopic {d : ℕ}
    (a : Ω^ (Fin d) (|toSSet.obj (E.E n)|) (E.rb n)) :
    RelGenLoop.Homotopic
      (RelHomotopyGroup.jStarGen (A := rightRange E n) (doubleConeCube E n a))
      (compressedConeCube E n a) := by
  apply (TriangularSuspensionDiagram.relCube_homotopic_iff _ _).2
  refine ⟨{
    toFun := fun vy ↦ shrinkRightCoordinate E n vy.1 (a (Fin.init vy.2)) (vy.2 (Fin.last d))
    continuous_toFun := continuous_shrinkRightCoordinate_comp E n continuous_fst
      (a.1.continuous.comp ((continuous_pi fun i : Fin d ↦ continuous_apply i.castSucc).comp continuous_snd))
      ((continuous_apply (Fin.last d)).comp continuous_snd)
    map_zero_left := fun y ↦ shrinkRightCoordinate_zero E n _ _
    map_one_left := fun _ ↦ rfl }, ?_⟩
  intro v
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [TriangularSuspensionDiagram.toProd_apply]
    change shrinkRightCoordinate E n v
      (a (Fin.init (Fin.snoc (α := fun _ ↦ I) x 1)))
      (Fin.snoc (α := fun _ ↦ I) x 1 (Fin.last d)) ∈ rightRange E n
    rw [Fin.init_snoc, Fin.snoc_last]
    exact shrinkRightCoordinate_finish E n _ _
  · intro x hx t
    rw [TriangularSuspensionDiagram.toProd_apply]
    change shrinkRightCoordinate E n v
      (a (Fin.init (Fin.snoc (α := fun _ ↦ I) x t)))
      (Fin.snoc (α := fun _ ↦ I) x t (Fin.last d)) = _
    rw [Fin.init_snoc]
    exact (congrArg (fun z ↦ shrinkRightCoordinate E n v z _)
      (show a x = E.rb n from a.2 x hx)).trans (shrinkRightCoordinate_base E n _ _)
  · intro x
    rw [TriangularSuspensionDiagram.toProd_apply]
    change shrinkRightCoordinate E n v
      (a (Fin.init (Fin.snoc (α := fun _ ↦ I) x 0)))
      (Fin.snoc (α := fun _ ↦ I) x 0 (Fin.last d)) = _
    rw [Fin.snoc_last]
    exact shrinkRightCoordinate_start E n _ _

end StableAdams.SequentialMappingCone.OrderedStableSuspension
