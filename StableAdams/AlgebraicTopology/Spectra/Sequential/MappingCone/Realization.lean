module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Circle
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Homeomorph
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.RealizedStructureAdjoint
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology MonoidalCategory StableAdams.GammaSpaceHomotopyTheory

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.SequentialCone

open PtSSet RealizationPiZero ProdSimplex

 theorem interval_realBase : realBase pointedInterval.{u} = Spectrum.intervalHomeo 1 := by
  rw [Spectrum.intervalHomeo_one]
  have h : (basepoint pointedInterval.{u}) = CircleQuotient.vertex 0 := by
    ext k a
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    ext j
    change (CircleQuotient.toMono (endpoint.{u} 1 k) j).val =
      (CircleQuotient.toMono ((CircleQuotient.vertex 0).app k a) j).val
    rw [CircleQuotient.vertex_app_toMono]
    rfl
  rw [realBase, h, ← simplex_naturality, simplex_stdSimplex]
  congr 2
  exact Subsingleton.elim _ _

abbrev RealCone (E : Spectrum.{u}) (n : ℕ) :=
  TopSmash (realBase (E.E n)) (ULift.up (1 : unitInterval))

abbrev RealSuspension (E : Spectrum.{u}) (n : ℕ) :=
  TopSmash (realBase (E.E n)) (ULift.up (Quot.mk boundaryRel 0))

def coneChart (E : Spectrum.{u}) (n : ℕ) (a : |toSSet.obj (E.E n)|) (t : unitInterval) :
    |toSSet.obj ((cone E).E n)| :=
  (realizationSmashHomeo (E.E n) pointedInterval).symm
    (TopSmash.mk (show KSpace (_ × _) from (a, Spectrum.intervalHomeo t)))

def suspensionChart (E : Spectrum.{u}) (n : ℕ) (a : |toSSet.obj (E.E n)|) (t : unitInterval) :
    |toSSet.obj ((suspension E).E n)| :=
  (realizationSmashHomeo (E.E n) ptCircle).symm
    (TopSmash.mk (show KSpace (_ × _) from (a, CircleRealization.edge t)))

theorem realized_quotient_chart (E : Spectrum.{u}) (n : ℕ)
    (a : |toSSet.obj (E.E n)|) (t : unitInterval) :
    SSet.toTop.map (toSSet.map ((quotient E).f n)) (coneChart E n a t) =
      suspensionChart E n a t := by
  symm
  exact OmegaSpectrumReplacement.realizationSmashHomeo_symm_natural_right (E.E n) intervalQuot a
    (Spectrum.intervalHomeo t)

end StableAdams.SequentialMappingCone.SequentialCone
