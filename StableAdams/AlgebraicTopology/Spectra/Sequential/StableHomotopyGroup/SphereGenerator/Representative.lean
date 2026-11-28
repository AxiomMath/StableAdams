module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.SuspensionSpectrum.SphereMap
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.Chart
public import StableAdams.Topology.Homotopy.HomotopyGroup.MapHom
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.ZeroSphere
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Suspension
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.SphereSpectrumGenerator
open StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.SequentialMappingCone.SequentialCone PtSSet Spectrum StableAdams.FreeSequentialSpectra StableAdams.SuspensionSpectrumHomEquiv
  StableAdams.LevelToStableHomotopyGroup StableAdams.SequentialMappingCone.OrderedStableSuspension
  StableAdams.SequentialMappingCone.RealizationSmashRetained StableAdams.SequentialMappingCone.SuspendedRealization

def vertexCube : Ω^ (Fin 0) (|toSSet.obj (StableAdams.FreeSequentialSpectra.sphere.{u}.E 0)|) (StableAdams.FreeSequentialSpectra.sphere.rb 0) :=
  (genLoopHomeoOfIsEmpty (Fin 0) (StableAdams.FreeSequentialSpectra.sphere.rb 0)).symm realOne

theorem vertexCube_apply (t : Fin 0 → I) : vertexCube.{u} t = realOne := rfl

theorem realOne_vertex : realOne.{u} = RealizationPiZero.vertex (⟨true⟩ :
    (toSSet.obj ptS0.{u}).obj (op ⦋0⦌)) := by
  apply unitHomeo.injective
  rw [unitHomeo_one]
  have h := RealizationPiZero.vertex_map (K := toSSet.obj ptS0.{u})
    (⟨true⟩ : (toSSet.obj ptS0).obj (op ⦋0⦌)) (𝟙 ⦋0⦌)
  change RealizationPiZero.vertex (⟨true⟩ : ULift.{u} Bool) =
    RealizationPiZero.simplex (K := toSSet.obj ptS0) (⟨true⟩ : ULift.{u} Bool) _ at h
  rw [h]
  exact (unitToDiscrete_simplex _ _).symm

theorem sphere_component_cube :
    componentHomotopy StableAdams.FreeSequentialSpectra.sphere.{u} (SSet.π₀.mk (⟨true⟩ : StableAdams.FreeSequentialSpectra.sphere.E 0 _⦋0⦌)) =
      ⟦vertexCube⟧ := by
  apply HomotopyGroup.pi0EquivZerothHomotopy.injective
  simp only [componentHomotopy, Equiv.trans_apply, Equiv.apply_symm_apply]
  change ZerothHomotopy.mk (RealizationPiZero.vertex (⟨true⟩ : ULift.{u} Bool)) =
    ZerothHomotopy.mk realOne
  exact congrArg ZerothHomotopy.mk realOne_vertex.symm

theorem sphereGenerator_original :
    sphereGenerator.{u} = levelToOrdered StableAdams.FreeSequentialSpectra.sphere 0 0 ⟦vertexCube⟧ := by
  unfold sphereGenerator vertexStable componentStable
  rw [sphere_component_cube]

def circleCube : Ω^ (Fin 1) (|toSSet.obj ((freeZero ptCircle.{u}).E 0)|)
    ((freeZero ptCircle).rb 0) :=
  ⟨⟨fun t ↦ CircleRealization.edge (t 0),
      CircleRealization.edge.continuous.comp (continuous_apply 0)⟩, by
    rintro t ⟨i,hi⟩
    have he : i = 0 := Fin.eq_zero i
    rw [he] at hi
    rcases hi with h | h
    · change CircleRealization.edge (t 0) = realBase ptCircle
      rw [h]
      exact edge_base_zero
    · change CircleRealization.edge (t 0) = realBase ptCircle
      rw [h]
      exact CircleRealization.edge_zero_eq_one.symm.trans edge_base_zero⟩

theorem circleCube_apply (t : Fin 1 → I) : circleCube.{u} t = CircleRealization.edge (t 0) := rfl

theorem freeCircle_positive :
    GenLoop.map (SSet.toTop.map (toSSet.map (freeCircleIso.{u}.hom.f 0))).hom
      (Spectrum.realBase_naturality (freeCircleIso.hom.f 0)) circleCube =
        positiveSuspension StableAdams.FreeSequentialSpectra.sphere 0 vertexCube := by
  apply GenLoop.ext
  intro t
  change SSet.toTop.map (toSSet.map (unitorS0 ptCircle).hom) (CircleRealization.edge (t 0)) =
    suspensionChart StableAdams.FreeSequentialSpectra.sphere 0 realOne (t (Fin.last 0))
  apply (realizationSmashHomeo ptS0 ptCircle).injective
  rw [realizationSmashHomeo_unitor]
  change TopSmash.mk (show KSpace (_ × _) from (realOne, CircleRealization.edge (t 0))) =
    (realizationSmashHomeo ptS0 ptCircle)
      ((realizationSmashHomeo ptS0 ptCircle).symm _)
  rw [Homeomorph.apply_symm_apply]
  rfl

def circleClass : (freeZero ptCircle.{u}).stableHomotopyGroup 1 :=
  levelToOrdered (freeZero ptCircle) 0 1 ⟦circleCube⟧

theorem circleClass_positive :
    stableHomotopyGroupMap freeCircleIso.{u}.hom 1 circleClass =
      levelToOrdered (StableAdams.SequentialMappingCone.SequentialCone.suspension StableAdams.FreeSequentialSpectra.sphere) 0 1
        ⟦positiveSuspension StableAdams.FreeSequentialSpectra.sphere 0 vertexCube⟧ := by
  change stableHomotopyGroupMap freeCircleIso.hom (orderedDegree 0 1)
    (levelToOrdered _ 0 1 ⟦circleCube⟧) = _
  rw [levelToOrdered_natural]
  exact congrArg (levelToOrdered _ 0 1) (congrArg Quotient.mk'' freeCircle_positive)

end StableAdams.SphereSpectrumGenerator
