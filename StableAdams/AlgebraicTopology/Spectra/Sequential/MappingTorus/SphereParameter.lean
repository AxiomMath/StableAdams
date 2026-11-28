module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Free.LevelZeroMap
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.Naturality
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SuspensionSpectrum.SphereMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Circle.TwoEdge
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.MappingTorusLoopClass
open PtSSet Spectrum StableAdams.SequentialMappingCone.SequentialCone StableAdams.SequentialMappingCone.OrderedStableSuspension
  StableAdams.FreeSequentialSpectra StableAdams.FreeSequentialSpectra.TwoEdges StableAdams.SuspensionSpectrumHomEquiv

theorem parameter_pre {E : Spectrum.{u}} {K L : SSet.{u}}
    (g : L ⟶ K) (e : K ⟶ toSSet.obj (E.E 0)) :
    tensorMapRight StableAdams.FreeSequentialSpectra.sphere g ≫ sphereParameter e =
      sphereParameter (g ≫ e) := by
  apply (Enriched.baseEquiv L ptS0 E).injective
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro b o
  obtain ⟨b⟩ := b
  cases b <;> cases o <;> rfl

theorem parameter_post {E F : Spectrum.{u}} {K : SSet.{u}}
    (e : K ⟶ toSSet.obj (E.E 0)) (f : E ⟶ F) :
    sphereParameter e ≫ f = sphereParameter (e ≫ toSSet.map (f.f 0)) := by
  apply (Enriched.baseEquiv K ptS0 F).injective
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro b o
  obtain ⟨b⟩ := b
  cases b
  · exact ((f.f 0).app k).map_point
  · cases o
    · exact ((f.f 0).app k).map_point
    · rfl

def freeParameter (K : PtSSet.{u}) :
    tensor StableAdams.FreeSequentialSpectra.sphere (toSSet.obj K) ⟶ freeZero K :=
  sphereParameter (𝟙 (toSSet.obj K))

def basedCollapsed {R : Spectrum.{u}} (x : (R.E 0).obj (op ⦋0⦌)) :
    freeZero O ⟶ suspension R :=
  freeZeroMap cO ≫ freeCircleIso.hom ≫ suspensionMap (sphereMap x)

theorem basedCollapsed_first {R : Spectrum.{u}} (x : (R.E 0).obj (op ⦋0⦌))
    (k : SimplexCategoryᵒᵖ) (t : interval.obj k) :
    ((basedCollapsed x).f 0).app k ((first (Equiv.swap 0 1)).app k t) =
      PointedSmash.mk ((vertexMap x).app k ⟨true⟩) (CircleQuotient.quot.app k t) := by
  change PointedSmash.mk ((vertexMap x).app k ⟨true⟩)
    ((collapseFirstRaw (Equiv.swap 0 1)).app k ((first (Equiv.swap 0 1)).app k t)) = _
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, first_collapseFirst]

theorem basedCollapsed_second {R : Spectrum.{u}} (x : (R.E 0).obj (op ⦋0⦌))
    (k : SimplexCategoryᵒᵖ) (t : interval.obj k) :
    ((basedCollapsed x).f 0).app k ((second (Equiv.swap 0 1)).app k t) =
      (((suspension R).E 0).obj k).point := by
  change PointedSmash.mk ((vertexMap x).app k ⟨true⟩)
    ((collapseFirstRaw (Equiv.swap 0 1)).app k ((second (Equiv.swap 0 1)).app k t)) = _
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, second_collapseFirst]
  exact PointedSmash.mk_point_right _

end StableAdams.MappingTorusLoopClass
