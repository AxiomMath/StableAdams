module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.Realization
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Associator
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension

open SequentialCone PtSSet StableAdams.GammaSpaceHomotopyTheory.Whitehead

variable (E : Spectrum.{u}) (n : ℕ)

theorem coneChart_base (t : I) : coneChart E n (E.rb n) t = (cone E).rb n := by
  apply (realizationSmashHomeo (E.E n) pointedInterval).injective
  rw [coneChart, Homeomorph.apply_symm_apply, realizationSmashHomeo_realBase]
  exact TopSmash.mk_eq_of_wedge (Or.inl rfl) (Or.inl rfl)

theorem coneChart_one (a : |toSSet.obj (E.E n)|) :
    coneChart E n a 1 = (cone E).rb n := by
  apply (realizationSmashHomeo (E.E n) pointedInterval).injective
  rw [coneChart, Homeomorph.apply_symm_apply, realizationSmashHomeo_realBase]
  exact TopSmash.mk_eq_of_wedge (Or.inr (interval_realBase.symm)) (Or.inl rfl)

theorem suspensionChart_base (t : I) :
    suspensionChart E n (E.rb n) t = (suspension E).rb n := by
  apply (realizationSmashHomeo (E.E n) ptCircle).injective
  rw [suspensionChart, Homeomorph.apply_symm_apply, realizationSmashHomeo_realBase]
  exact TopSmash.mk_eq_of_wedge (Or.inl rfl) (Or.inl rfl)

theorem suspensionChart_endpoint (a : |toSSet.obj (E.E n)|) {t : I}
    (ht : t = 0 ∨ t = 1) : suspensionChart E n a t = (suspension E).rb n := by
  apply (realizationSmashHomeo (E.E n) ptCircle).injective
  rw [suspensionChart, Homeomorph.apply_symm_apply, realizationSmashHomeo_realBase]
  have he : CircleRealization.edge t = realBase ptCircle := by
    apply CircleRealization.circleHomeo.injective
    rw [CircleRealization.circleHomeo_edge, CircleRealization.circleHomeo_realBase]
    exact Quot.sound ⟨ht, Or.inl rfl⟩
  exact TopSmash.mk_eq_of_wedge (Or.inr he) (Or.inl rfl)

theorem continuous_coneChart_comp {Z : Type} [TopologicalSpace Z] [SequentialSpace Z]
    {a : Z → |toSSet.obj (E.E n)|} {t : Z → I} (ha : Continuous a) (ht : Continuous t) :
    Continuous fun z ↦ coneChart E n (a z) (t z) :=
  (realizationSmashHomeo (E.E n) pointedInterval).symm.continuous.comp
    (TopSmash.continuous_mk.comp
      (TriangularSuspensionDiagram.continuous_toKSpace_of
        (Y := |toSSet.obj (E.E n)| × |toSSet.obj pointedInterval|)
        (fun z ↦ (a z, Spectrum.intervalHomeo (t z)))
        (ha.prodMk (Spectrum.intervalHomeo.continuous.comp ht))))

theorem continuous_suspensionChart_comp {Z : Type} [TopologicalSpace Z] [SequentialSpace Z]
    {a : Z → |toSSet.obj (E.E n)|} {t : Z → I} (ha : Continuous a) (ht : Continuous t) :
    Continuous fun z ↦ suspensionChart E n (a z) (t z) :=
  (realizationSmashHomeo (E.E n) ptCircle).symm.continuous.comp
    (TopSmash.continuous_mk.comp
      (TriangularSuspensionDiagram.continuous_toKSpace_of
        (Y := |toSSet.obj (E.E n)| × |toSSet.obj ptCircle|)
        (fun z ↦ (a z, CircleRealization.edge (t z)))
        (ha.prodMk (CircleRealization.edge.continuous.comp ht))))

def positiveSuspension {d : ℕ} (a : Ω^ (Fin d) (|toSSet.obj (E.E n)|) (E.rb n)) :
    Ω^ (Fin (d + 1)) (|toSSet.obj ((suspension E).E n)|) ((suspension E).rb n) :=
  ⟨⟨fun y ↦ suspensionChart E n (a (Fin.init y)) (y (Fin.last d)),
    continuous_suspensionChart_comp E n
      (a.1.continuous.comp (continuous_pi fun i ↦ continuous_apply i.castSucc))
      (continuous_apply _)⟩, fun y ⟨i, hi⟩ ↦ by
    change suspensionChart E n (a (Fin.init y)) (y (Fin.last d)) = _
    refine Fin.lastCases (fun h ↦ suspensionChart_endpoint E n _ h) (fun j h ↦ ?_) i hi
    rw [show a (Fin.init y) = E.rb n from a.2 _ ⟨j, h⟩]
    exact suspensionChart_base E n _⟩

end StableAdams.SequentialMappingCone.OrderedStableSuspension
