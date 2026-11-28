module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.Chart
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.Collapse
public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.CubeCoordinates
import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.ConeBaseInclusion
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension

open SequentialCone PtSSet StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup

def rangeBase {X Y : PtTop.{u}} (f : X ⟶ Y) : Set.range f.f :=
  ⟨Y.pt, ⟨X.pt, f.map_pt⟩⟩

variable (E : Spectrum.{u}) (n : ℕ)

abbrev incomingRange := Set.range (Spectrum.realMap (inclusion E) n).f
abbrev incomingBase : incomingRange E n := rangeBase (Spectrum.realMap (inclusion E) n)
abbrev rightRange := Set.range (Spectrum.realMap (right E) n).f
abbrev rightBase : rightRange E n := rangeBase (Spectrum.realMap (right E) n)

def incomingRangeMap : C(|toSSet.obj (E.E n)|, incomingRange E n) :=
  ⟨fun a ↦ ⟨(Spectrum.realMap (inclusion E) n).f a, ⟨a, rfl⟩⟩,
    (Spectrum.realMap (inclusion E) n).f.continuous.subtype_mk _⟩

theorem incomingRangeMap_base : incomingRangeMap E n (E.rb n) = incomingBase E n :=
  Subtype.ext (Spectrum.realMap (inclusion E) n).map_pt

def relativeConeCube {d : ℕ} (a : Ω^ (Fin d) (|toSSet.obj (E.E n)|) (E.rb n)) :
    RelGenLoop (d + 1) (|toSSet.obj ((cone E).E n)|) (incomingRange E n) (incomingBase E n) :=
  ⟨⟨fun y ↦ coneChart E n (a (Fin.init y)) (unitInterval.symm (y (Fin.last d))),
    continuous_coneChart_comp E n
      (a.1.continuous.comp (continuous_pi fun i ↦ continuous_apply i.castSucc))
      (unitInterval.continuous_symm.comp (continuous_apply _))⟩,
    (TriangularSuspensionDiagram.relCube_mem_iff_prod _).2 (by
      refine ⟨?_, ?_, ?_⟩
      · intro x
        rw [TriangularSuspensionDiagram.toProd_apply]
        change coneChart E n (a (Fin.init (Fin.snoc (α := fun _ ↦ I) x 1)))
          (unitInterval.symm (Fin.snoc (α := fun _ ↦ I) x 1 (Fin.last d))) ∈ incomingRange E n
        rw [Fin.init_snoc, Fin.snoc_last, unitInterval.symm_one, coneChart_zero]
        exact ⟨a x, rfl⟩
      · intro x hx t
        rw [TriangularSuspensionDiagram.toProd_apply]
        change coneChart E n (a (Fin.init (Fin.snoc (α := fun _ ↦ I) x t)))
          (unitInterval.symm (Fin.snoc (α := fun _ ↦ I) x t (Fin.last d))) = _
        rw [Fin.init_snoc]
        exact (congrArg (fun z ↦ coneChart E n z _) (show a x = E.rb n from a.2 x hx)).trans
          (coneChart_base E n _)
      · intro x
        rw [TriangularSuspensionDiagram.toProd_apply]
        change coneChart E n (a (Fin.init (Fin.snoc (α := fun _ ↦ I) x 0)))
          (unitInterval.symm (Fin.snoc (α := fun _ ↦ I) x 0 (Fin.last d))) = _
        rw [Fin.snoc_last, unitInterval.symm_zero]
        exact coneChart_one E n _)⟩

theorem relativeConeCube_snoc {d : ℕ}
    (a : Ω^ (Fin d) (|toSSet.obj (E.E n)|) (E.rb n)) (x : I^ Fin d) (t : I) :
    (relativeConeCube E n a).1 (Fin.snoc x t) = coneChart E n (a x) (unitInterval.symm t) := by
  change coneChart E n (a (Fin.init (Fin.snoc (α := fun _ ↦ I) x t)))
    (unitInterval.symm (Fin.snoc (α := fun _ ↦ I) x t (Fin.last d))) = _
  rw [Fin.init_snoc, Fin.snoc_last]

theorem relativeConeCube_boundary {d : ℕ}
    (a : Ω^ (Fin d) (|toSSet.obj (E.E n)|) (E.rb n)) :
    RelHomotopyGroup.bdGen (relativeConeCube E n a) =
      GenLoop.map (incomingRangeMap E n) (incomingRangeMap_base E n) a := by
  apply GenLoop.ext
  intro x
  apply Subtype.ext
  rw [RelHomotopyGroup.bdGen_apply, TriangularSuspensionDiagram.inclToTop_eq_snoc, relativeConeCube_snoc,
    unitInterval.symm_one, coneChart_zero]
  rfl

def conePairMap : BasedPairMap (incomingRange E n) (rightRange E n)
    (incomingBase E n) (rightBase E n) where
  toContinuousMap := (Spectrum.realMap (left E) n).f
  mapsTo' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨(Spectrum.realMap (inclusion E) n).f a, ?_⟩
    rw [← coneChart_zero]
    exact (doubleCone_seam E n a).symm
  map_basepoint' := (Spectrum.realMap (left E) n).map_pt

end StableAdams.SequentialMappingCone.OrderedStableSuspension
