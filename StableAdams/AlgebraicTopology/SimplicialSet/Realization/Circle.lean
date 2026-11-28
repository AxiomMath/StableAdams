module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.RealizedStructureMap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.Special.Realization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized circle is `I/∂I`

The realization of the simplicial circle `C = Δ[1]/∂Δ[1]` is homeomorphic to the quotient of the
unit interval collapsing its two endpoints, by a pointed homeomorphism sending the realized edge
coordinate `t` to its class. Realization preserves the coequalizer
`Δ[0] ⇉ Δ[1] → C` (`CircleQuotient.isColimit`).
-/

open CategoryTheory Limits Opposite Simplicial Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

/-- The relation collapsing the boundary `{0, 1}` of the unit interval. -/
def boundaryRel (s t : unitInterval) : Prop :=
  (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)

/-- The quotient `I/∂I`. -/
abbrev IntervalModBoundary : Type := Quot boundaryRel

namespace CircleRealization

open RealizationPiZero Spectrum CircleQuotient

/-- The realized edge `I → |C|`. -/
noncomputable def edge : C(unitInterval, |PtSSet.toSSet.obj ptCircle.{u}|) :=
  ⟨fun t => SSet.toTop.map quot (intervalHomeo t),
    (SSet.toTop.map _).hom.continuous.comp intervalHomeo.continuous⟩

lemma intervalHomeo_eq_vertex (i : Fin 2) (t : unitInterval)
    (ht : intervalHomeo.{u} t = simplex ((vertex.{u} i).app _
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) (default : stdSimplex ℝ (Fin 1))) :
    intervalHomeo.{u} t = SSet.toTop.map (vertex i) (stdSimplexHomeo 0 default) := by
  rw [ht, ← simplex_naturality, simplex_stdSimplex]
  congr 2
  exact Subsingleton.elim _ _

lemma edge_zero_eq_one : edge.{u} 0 = edge 1 := by
  change SSet.toTop.map quot (intervalHomeo 0) = SSet.toTop.map quot (intervalHomeo 1)
  rw [intervalHomeo_eq_vertex 1 0 intervalHomeo_zero, intervalHomeo_eq_vertex 0 1 intervalHomeo_one,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, condition]

lemma edge_boundary {s t : unitInterval} (h : boundaryRel s t) : edge.{u} s = edge t := by
  obtain ⟨hs | hs, ht | ht⟩ := h
  · rw [hs, ht]
  · rw [hs, ht]; exact edge_zero_eq_one
  · rw [hs, ht]; exact edge_zero_eq_one.symm
  · rw [hs, ht]

/-- `I/∂I → |C|`. -/
noncomputable def fromQuot : IntervalModBoundary → |PtSSet.toSSet.obj ptCircle.{u}| :=
  Quot.lift edge fun _ _ h => edge_boundary h

lemma continuous_fromQuot : Continuous fromQuot.{u} :=
  continuous_quot_lift _ edge.continuous

/-- The cofork `|Δ[1]| → I/∂I`. -/
noncomputable def coforkTo : |(Δ[1] : SSet.{u})| ⟶ TopCat.of (ULift.{u} IntervalModBoundary) :=
  TopCat.ofHom ⟨fun a => ⟨Quot.mk _ (intervalHomeo.symm a)⟩,
    continuous_uliftUp.comp (continuous_quot_mk.comp intervalHomeo.symm.continuous)⟩

lemma coforkTo_condition :
    SSet.toTop.map (vertex.{u} 0) ≫ coforkTo = SSet.toTop.map (vertex 1) ≫ coforkTo := by
  refine ConcreteCategory.hom_ext _ _ fun a => ?_
  have ha : a = stdSimplexHomeo 0 default := Subsingleton.elim _ _
  subst ha
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  change (⟨Quot.mk _ (intervalHomeo.symm (SSet.toTop.map (vertex 0) _))⟩ : ULift _) =
    ⟨Quot.mk _ (intervalHomeo.symm (SSet.toTop.map (vertex 1) _))⟩
  rw [← intervalHomeo_eq_vertex 0 1 intervalHomeo_one,
    ← intervalHomeo_eq_vertex 1 0 intervalHomeo_zero, Homeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply]
  exact congrArg ULift.up (Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩)

/-- The realized coequalizer. -/
noncomputable def realIsColimit :
    IsColimit (Cofork.ofπ (SSet.toTop.map quot.{u}) (by rw [← Functor.map_comp,
      ← Functor.map_comp, condition]) : Cofork (SSet.toTop.map (vertex.{u} 0))
        (SSet.toTop.map (vertex 1))) :=
  isColimitCoforkMapOfIsColimit SSet.toTop condition isColimit

/-- `|C| → I/∂I`. -/
noncomputable def toQuot : |PtSSet.toSSet.obj ptCircle.{u}| ⟶
    TopCat.of (ULift.{u} IntervalModBoundary) :=
  (Cofork.IsColimit.desc' realIsColimit coforkTo coforkTo_condition).1

lemma toQuot_quot (a : |(Δ[1] : SSet.{u})|) :
    toQuot (SSet.toTop.map quot a) = ⟨Quot.mk _ (intervalHomeo.symm a)⟩ := by
  have := (Cofork.IsColimit.desc' realIsColimit coforkTo coforkTo_condition).2
  exact ConcreteCategory.congr_hom this a

lemma toTop_quot_surjective : Function.Surjective (SSet.toTop.map quot.{u}) := by
  intro w
  obtain ⟨n, s, t, rfl⟩ := exists_simplex w
  obtain ⟨j⟩ := s
  refine ⟨simplex (K := (Δ[1] : SSet.{u})) (ofMono (K := op ⦋n⦌) (Circle.uncut (k := n) j)) t,
    ?_⟩
  have hj : CircleQuotient.quot.{u}.app (op ⦋n⦌) (ofMono (K := op ⦋n⦌) (Circle.uncut (k := n) j)) =
      ⟨j⟩ := by
    exact congrArg ULift.up (Circle.act_uncut (k := n) j)
  rw [simplex_naturality, hj]

/-- **The realized circle**: `|C| ≃ₜ I/∂I`, sending the realized edge coordinate to its class. -/
noncomputable def circleHomeo : |PtSSet.toSSet.obj ptCircle.{u}| ≃ₜ IntervalModBoundary where
  toFun w := (toQuot w).down
  invFun := fromQuot
  left_inv w := by
    obtain ⟨a, rfl⟩ := toTop_quot_surjective w
    change fromQuot (toQuot (SSet.toTop.map quot a)).down = _
    rw [toQuot_quot]
    change edge (intervalHomeo.symm a) = _
    change SSet.toTop.map quot (intervalHomeo (intervalHomeo.symm a)) = _
    rw [Homeomorph.apply_symm_apply]
  right_inv q := by
    obtain ⟨t, rfl⟩ := Quot.exists_rep q
    change (toQuot (SSet.toTop.map quot (intervalHomeo t))).down = _
    rw [toQuot_quot, Homeomorph.symm_apply_apply]
  continuous_toFun := continuous_uliftDown.comp toQuot.hom.continuous
  continuous_invFun := continuous_fromQuot

lemma circleHomeo_edge (t : unitInterval) : circleHomeo.{u} (edge t) = Quot.mk _ t := by
  apply circleHomeo.symm.injective
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The homeomorphism is pointed: the realized basepoint goes to the class of the boundary. -/
lemma circleHomeo_realBase :
    circleHomeo.{u} (PtSSet.realBase ptCircle) = Quot.mk _ 0 := by
  rw [← circleHomeo_edge]
  congr 1
  change PtSSet.realBase ptCircle = SSet.toTop.map quot (intervalHomeo 0)
  rw [intervalHomeo_eq_vertex 1 0 intervalHomeo_zero, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp]
  symm
  apply PtSSet.toTop_map_const_eq_realBase
  intro K a
  exact vertex_comp_quot 1 K a

end CircleRealization

end StableAdams.GammaSpaceHomotopyTheory
