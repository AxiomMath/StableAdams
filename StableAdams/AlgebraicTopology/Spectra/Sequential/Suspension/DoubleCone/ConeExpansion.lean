module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.ConeCompression
import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.ConeBaseInclusion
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

def expandLeftClock (v t : I) : I := Set.Icc.convexComb (leftClock t) (unitInterval.symm t) v

theorem continuous_expandLeftClock : Continuous fun vt : I × I ↦ expandLeftClock vt.1 vt.2 :=
  Set.Icc.continuous_convexComb_prod.comp ((continuous_leftClock.comp continuous_snd).prodMk
    ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst))

@[simp] theorem expandLeftClock_zero (t : I) : expandLeftClock 0 t = leftClock t :=
  Set.Icc.convexComb_zero _ _

@[simp] theorem expandLeftClock_one (t : I) : expandLeftClock 1 t = unitInterval.symm t :=
  Set.Icc.convexComb_one _ _

@[simp] theorem expandLeftClock_start (v : I) : expandLeftClock v 0 = 1 := by
  simp [expandLeftClock]

@[simp] theorem expandLeftClock_finish (v : I) : expandLeftClock v 1 = 0 := by
  simp [expandLeftClock]

variable (E : Spectrum.{u}) (n : ℕ)

theorem expandLeft_homotopic {d : ℕ}
    (a : Ω^ (Fin d) (|toSSet.obj (E.E n)|) (E.rb n)) :
    RelGenLoop.Homotopic (compressedConeCube E n a)
      (RelGenLoop.map (conePairMap E n) (relativeConeCube E n a)) := by
  apply (TriangularSuspensionDiagram.relCube_homotopic_iff _ _).2
  refine ⟨{
    toFun := fun vy ↦ (Spectrum.realMap (left E) n).f
      (coneChart E n (a (Fin.init vy.2)) (expandLeftClock vy.1 (vy.2 (Fin.last d))))
    continuous_toFun := (Spectrum.realMap (left E) n).f.continuous.comp
      (continuous_coneChart_comp E n
        (a.1.continuous.comp ((continuous_pi fun i : Fin d ↦ continuous_apply i.castSucc).comp continuous_snd))
        (continuous_expandLeftClock.comp (continuous_fst.prodMk
          ((continuous_apply (A := fun _ : Fin (d + 1) ↦ I) (Fin.last d)).comp continuous_snd)) :))
    map_zero_left := fun y ↦ by
      change (Spectrum.realMap (left E) n).f
        (coneChart E n (a (Fin.init y)) (expandLeftClock 0 (y (Fin.last d)))) = _
      rw [expandLeftClock_zero]
      exact (shrinkRightCoordinate_one E n _ _).symm
    map_one_left := fun y ↦ by
      change (Spectrum.realMap (left E) n).f
        (coneChart E n (a (Fin.init y)) (expandLeftClock 1 (y (Fin.last d)))) = _
      rw [expandLeftClock_one]
      rfl }, ?_⟩
  intro v
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [TriangularSuspensionDiagram.toProd_apply]
    change (Spectrum.realMap (left E) n).f
      (coneChart E n (a (Fin.init (Fin.snoc (α := fun _ ↦ I) x 1)))
        (expandLeftClock v (Fin.snoc (α := fun _ ↦ I) x 1 (Fin.last d)))) ∈ rightRange E n
    rw [Fin.init_snoc, Fin.snoc_last, expandLeftClock_finish, doubleCone_seam]
    exact ⟨_, rfl⟩
  · intro x hx t
    rw [TriangularSuspensionDiagram.toProd_apply]
    change (Spectrum.realMap (left E) n).f
      (coneChart E n (a (Fin.init (Fin.snoc (α := fun _ ↦ I) x t)))
        (expandLeftClock v (Fin.snoc (α := fun _ ↦ I) x t (Fin.last d)))) = _
    rw [Fin.init_snoc, Fin.snoc_last]
    have hb := (congrArg (fun z ↦ coneChart E n z (expandLeftClock v t))
      (show a x = E.rb n from a.2 x hx)).trans (coneChart_base E n (expandLeftClock v t))
    exact (congrArg (Spectrum.realMap (left E) n).f hb).trans
      (Spectrum.realMap (left E) n).map_pt
  · intro x
    rw [TriangularSuspensionDiagram.toProd_apply]
    change (Spectrum.realMap (left E) n).f
      (coneChart E n (a (Fin.init (Fin.snoc (α := fun _ ↦ I) x 0)))
        (expandLeftClock v (Fin.snoc (α := fun _ ↦ I) x 0 (Fin.last d)))) = _
    rw [Fin.snoc_last, expandLeftClock_start, coneChart_one]
    exact (Spectrum.realMap (left E) n).map_pt

theorem doubleCone_relative_homotopic {d : ℕ}
    (a : Ω^ (Fin d) (|toSSet.obj (E.E n)|) (E.rb n)) :
    RelGenLoop.Homotopic
      (RelHomotopyGroup.jStarGen (a := rightBase E n) (doubleConeCube E n a))
      (RelGenLoop.map (conePairMap E n) (relativeConeCube E n a)) :=
  (shrinkRight_homotopic E n a).trans (expandLeft_homotopic E n a)

theorem doubleCone_relative_class {d : ℕ}
    (a : Ω^ (Fin d) (|toSSet.obj (E.E n)|) (E.rb n)) :
    (⟦RelHomotopyGroup.jStarGen (a := rightBase E n) (doubleConeCube E n a)⟧ :
      π_rel (d + 1) (|toSSet.obj ((doubleCone E).E n)|) (rightRange E n) (rightBase E n)) =
      ⟦RelGenLoop.map (conePairMap E n) (relativeConeCube E n a)⟧ :=
  Quotient.sound (doubleCone_relative_homotopic E n a)

end StableAdams.SequentialMappingCone.OrderedStableSuspension
