module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.Collapse
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.Realization
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Functor
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology MonoidalCategory StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension

open SequentialCone PtSSet RealizationPiZero ProdSimplex CircleQuotient

variable (E : Spectrum.{u}) (n : ℕ)

def incomingPair : toSSet.obj (E.E n) ⟶ toSSet.obj (E.E n) ⊗ toSSet.obj pointedInterval :=
  CartesianMonoidalCategory.lift (𝟙 _) (toStdZero _ ≫ vertex 1)

theorem incomingPair_smashQuot :
    incomingPair E n ≫ smashQuot (E.E n) pointedInterval = toSSet.map ((inclusion E).f n) := by
  ext k a
  change PointedSmash.mk (X := (E.E n).obj k) (Y := pointedInterval.obj k) a ((vertex 1).app k ((toStdZero _).app k a)) =
    PointedSmash.mk (X := (E.E n).obj k) (Y := pointedInterval.obj k) a (endpoint 0 k)
  congr 1

theorem realized_incomingPair (a : |toSSet.obj (E.E n)|) :
    cgwhProductHomeo _ _ (SSet.toTop.map (incomingPair E n) a) =
      (show KSpace (_ × _) from (a, Spectrum.intervalHomeo 0)) := by
  rw [cgwhProductHomeo_apply]
  apply Prod.ext
  · change SSet.toTop.map (CartesianMonoidalCategory.fst _ _)
      (SSet.toTop.map (incomingPair E n) a) = a
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
    change SSet.toTop.map (𝟙 _) a = a
    rw [CategoryTheory.Functor.map_id]
    rfl
  · change SSet.toTop.map (CartesianMonoidalCategory.snd _ _)
      (SSet.toTop.map (incomingPair E n) a) = Spectrum.intervalHomeo 0
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
    change SSet.toTop.map (toStdZero _ ≫ vertex 1) a = Spectrum.intervalHomeo 0
    rw [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
    rw [CircleRealization.intervalHomeo_eq_vertex 1 0 Spectrum.intervalHomeo_zero]
    congr 1
    apply (stdSimplexHomeo 0).symm.injective
    exact Subsingleton.elim _ _

theorem coneChart_zero (a : |toSSet.obj (E.E n)|) :
    coneChart E n a 0 = (Spectrum.realMap (inclusion E) n).f a := by
  apply (realizationSmashHomeo (E.E n) pointedInterval).injective
  rw [coneChart, Homeomorph.apply_symm_apply]
  change _ = realizationSmashHomeo _ _ (SSet.toTop.map (toSSet.map ((inclusion E).f n)) a)
  rw [← incomingPair_smashQuot, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply,
    realizationSmashHomeo_smashQuot, realized_incomingPair]

theorem doubleCone_seam (a : |toSSet.obj (E.E n)|) :
    (Spectrum.realMap (left E) n).f (coneChart E n a 0) =
      (Spectrum.realMap (right E) n).f (coneChart E n a 0) := by
  rw [coneChart_zero]
  have h : inclusion E ≫ left E = inclusion E ≫ right E := pushout.condition
  have hh := congrArg (fun f ↦ (Spectrum.realMap f n).f a) h
  simpa only [Spectrum.realMap_comp, PtTop.comp_f, ContinuousMap.comp_apply] using hh

end StableAdams.SequentialMappingCone.OrderedStableSuspension
