module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.ClosedLoop
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.SphereParameter
import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.ClosedLoopCollapse
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.MappingTorusLoopClass
open PtSSet Spectrum StableAdams.SequentialMappingCone.SequentialCone StableAdams.SuspensionSpectrumHomEquiv
  StableAdams.FreeSequentialSpectra StableAdams.FreeSequentialSpectra.TwoEdges

def parameterReadout {E : Spectrum.{u}} {K : SSet.{u}}
    (H : tensor StableAdams.FreeSequentialSpectra.sphere K ⟶ E) : K ⟶ toSSet.obj (E.E 0) :=
  plusRestrict ((unitorS0 (plus.obj K)).hom ≫ H.f 0)

theorem parameterReadout_parameter {E : Spectrum.{u}} {K : SSet.{u}}
    (e : K ⟶ toSSet.obj (E.E 0)) : parameterReadout (sphereParameter e) = e := by
  unfold parameterReadout
  rw [sphereParameter_zero, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rfl

theorem sphereParameter_readout {E : Spectrum.{u}} {K : SSet.{u}}
    (H : tensor StableAdams.FreeSequentialSpectra.sphere K ⟶ E) :
    sphereParameter (parameterReadout H) = H := by
  apply (Enriched.baseEquiv K ptS0 E).injective
  change (unitorS0 (plus.obj K)).inv ≫ plusLift (parameterReadout H) = H.f 0
  rw [parameterReadout, show plusLift (plusRestrict ((unitorS0 (plus.obj K)).hom ≫ H.f 0)) =
    (unitorS0 (plus.obj K)).hom ≫ H.f 0 from (plusEquiv.left_inv _)]
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem parameterReadout_post {E F : Spectrum.{u}} {K : SSet.{u}}
    (H : tensor StableAdams.FreeSequentialSpectra.sphere K ⟶ E) (f : E ⟶ F) :
    parameterReadout (H ≫ f) = parameterReadout H ≫ toSSet.map (f.f 0) := rfl

theorem parameterReadout_pre {E : Spectrum.{u}} {K L : SSet.{u}}
    (H : tensor StableAdams.FreeSequentialSpectra.sphere K ⟶ E) (g : L ⟶ K) :
    parameterReadout (tensorMapRight StableAdams.FreeSequentialSpectra.sphere g ≫ H) =
      g ≫ parameterReadout H := by
  conv_lhs => rw [← sphereParameter_readout H]
  rw [parameter_pre, parameterReadout_parameter]

def closedParameter {R : Spectrum.{u}} (f : R ⟶ R) (x : (R.E 0).obj (op ⦋0⦌))
    (c : (toSSet.obj (R.E 0)).Edge ((f.f 0).app _ x) x) :
    shape (Equiv.swap 0 1) ⟶ toSSet.obj ((parallelCylinder (𝟙 R) f).E 0) :=
  parameterReadout (closedFamily f x c)

theorem closedParameter_first {R : Spectrum.{u}} (f : R ⟶ R)
    (x : (R.E 0).obj (op ⦋0⦌)) (c : (toSSet.obj (R.E 0)).Edge ((f.f 0).app _ x) x) :
    first (Equiv.swap 0 1) ≫ closedParameter f x c = parameterReadout (intervalFamily f x) := by
  rw [closedParameter, ← parameterReadout_pre, closedFamily_first]

theorem closedParameter_second {R : Spectrum.{u}} (f : R ⟶ R)
    (x : (R.E 0).obj (op ⦋0⦌)) (c : (toSSet.obj (R.E 0)).Edge ((f.f 0).app _ x) x) :
    second (Equiv.swap 0 1) ≫ closedParameter f x c = parameterReadout (closingFamily f x c) := by
  rw [closedParameter, ← parameterReadout_pre, closedFamily_second]

theorem closedParameter_collapse {R : Spectrum.{u}} (f : R ⟶ R)
    (x : (R.E 0).obj (op ⦋0⦌)) (c : (toSSet.obj (R.E 0)).Edge ((f.f 0).app _ x) x) :
    closedParameter f x c ≫ toSSet.map ((collapse (𝟙 R) f).f 0) =
      toSSet.map ((basedCollapsed x).f 0) := by
  rw [closedParameter, ← parameterReadout_post, closedFamily_collapse,
    freeParameter, parameter_post, parameterReadout_parameter, Category.id_comp]

end StableAdams.MappingTorusLoopClass
