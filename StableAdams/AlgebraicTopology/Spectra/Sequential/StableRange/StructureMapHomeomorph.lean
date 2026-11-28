module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.SuspensionCircleLeft
import all Mathlib.AlgebraicTopology.SingularSet
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.Topology.MappingSpace.CubicalSphere
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableRange.ReducedCubeSuspensionChart
import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import StableAdams.Tactic.Extensions

@[expose] public section

open Simplicial CategoryTheory StableAdams.SequentialMappingCone.SuspendedRealization StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram
open StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest
open scoped unitInterval
noncomputable section
namespace StableAdams.GammaSpaceHomotopyTheory.Spectrum

variable (E : Spectrum.{0}) (n : ℕ) [IsIso (E.σ n)]

def realSigmaHomeomorph : Susp (E.rb n) ≃ₜ |PtSSet.toSSet.obj (E.E (n+1))| :=
  (leftHomeomorph (E.E n)).trans (TopCat.homeoOfIso
    (SSet.toTop.mapIso (PtSSet.toSSet.mapIso (asIso (E.σ n)))))

theorem realSigmaHomeomorph_sm (t : unitInterval) (x : |PtSSet.toSSet.obj (E.E n)|) :
    E.realSigmaHomeomorph n (sm (E.rb n) t x) = E.realStruct n (x,t) :=
  original_structure E n _

private theorem pi_bijective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (e : X ≃ₜ Y) (h : e x = y) (q : ℕ) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin q) (⟨e,e.continuous⟩ : C(X,Y)) h) := by
  convert (HomotopyGroup.homeomorphEquivOfEq (N := Fin q) e h).bijective using 1
  funext a
  induction a using Quotient.inductionOn with | h v => exact rfl

theorem suspHom_bijective_of_structureIso (d s : ℕ) [NeZero d]
    (u : CubeSphere d ≃ₜ |PtSSet.toSSet.obj (E.E n)|) (hu : u (sphereBase d) = E.rb n)
    (hr : s+2 ≤ 2*d-2) : Function.Bijective (E.suspHom n s) := by
  let a : PtMapSet (sphereBase d) (E.rb n) := ⟨⟨u,u.continuous⟩,hu⟩
  apply E.suspHom_bijective_of_cubeCharts n d s a hr (pi_bijective u hu _)
  let v := E.realSigmaHomeomorph n
  let w := nextCubeChartHomeomorph d E n u hu v
  have eqn : (⟨w,w.continuous⟩ : C(_,_)) = (E.nextCubeChart n d a).val :=
    ContinuousMap.ext (nextCubeChartHomeomorph_apply d E n u hu v (E.realSigmaHomeomorph_sm n))
  have h := (E.nextCubeChart n d a).property
  rw [← eqn] at h
  have he : E.nextCubeChart n d a = ⟨⟨w,w.continuous⟩,h⟩ := Subtype.ext eqn.symm
  rw [he]
  exact pi_bijective w h _

end StableAdams.GammaSpaceHomotopyTheory.Spectrum
