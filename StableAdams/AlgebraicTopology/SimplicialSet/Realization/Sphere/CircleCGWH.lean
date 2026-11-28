module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Circle
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Sphere.Circle
import all Mathlib.AlgebraicTopology.TopologicalSimplex
import all Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import all Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import all Mathlib.Analysis.Convex.StdSimplex
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.Basic.Real.Basic
import all Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import all Mathlib.Geometry.Convex.ConvexSpace.Topology
import all Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import all Mathlib.CategoryTheory.Iso
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized simplicial circle is the native circle `C_t = I/∂I`, at every universe

* `intervalModBoundaryHomeo : IntervalModBoundary ≃ₜ PtCGWH.circle.{u}` — the two quotients of the
  unit interval by `∂I = {0, 1}` (the universe-`0` `StableAdams.GammaSpaceHomotopyTheory.IntervalModBoundary` and the native
  `CircleT.{u} = ULift.{u} I / ∂I`) are identified by `[t] ↦ circleMk ⟨t⟩`.
* `circleRealHomeoU : |ptCircle.{u}| ≃ₜ PtCGWH.circle.{u}` — `StableAdams.GammaSpaceHomotopyTheory.CircleRealization.circleHomeo`
  followed by the above; it sends the realized edge coordinate `t` to `circleMk ⟨t⟩`, the realized
  basepoint to `circle.pt`, and factors the realized quotient `|Δ[1]| → |C|` through `circleMk`.
* At `u = 0` it *equals* the universe-zero comparison `SimplicialCircleRealization.ptCircleRealizationHomeo`, and composed
  with the realized `SymSp.circleIsoSSet : SSet.S1 ≅ ptCircle.{0}` it is
  `SimplicialCircleRealization.circleRealizationHomeo` (Mathlib's `SSet.S1`, kept at universe `0`).
-/

open CategoryTheory Limits Simplicial Topology

universe u

namespace StableAdams.SectionedFibrationClassification.RealizedSmashPower

open StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.CircleRealization

/-- `I/∂I` (universe `0`, `StableAdams.GammaSpaceHomotopyTheory`) to the native circle `PtCGWH.circle.{u}`. -/
def toCircle : IntervalModBoundary → PtCGWH.circle.{u} :=
  Quot.lift (fun t : unitInterval => circleMk.{u} (ULift.up t)) fun _ _ h =>
    circleMk_eq_iff.2 (Or.inr ⟨h.1, h.2⟩)

/-- The native circle `PtCGWH.circle.{u}` to `I/∂I`. -/
def fromCircle : CircleT.{u} → IntervalModBoundary :=
  Quot.lift (fun x : IU.{u} => (Quot.mk boundaryRel x.down : IntervalModBoundary))
    fun _ _ (h : _ ∧ _) => Quot.sound ⟨h.1, h.2⟩

/-- **`I/∂I ≃ₜ C_t`**: the two models of the interval modulo its boundary. -/
def intervalModBoundaryHomeo : IntervalModBoundary ≃ₜ PtCGWH.circle.{u} where
  toFun := toCircle
  invFun := fromCircle
  left_inv q := by
    induction q using Quot.ind
    rfl
  right_inv x := by
    induction x using Quot.ind
    rfl
  continuous_toFun := continuous_quot_lift _ (circleMk.{u}.continuous.comp continuous_uliftUp)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_uliftDown)

@[simp] lemma intervalModBoundaryHomeo_mk (t : unitInterval) :
    intervalModBoundaryHomeo.{u} (Quot.mk _ t) = circleMk.{u} (ULift.up t) := rfl

lemma intervalModBoundaryHomeo_symm_circleMk (x : IU.{u}) :
    intervalModBoundaryHomeo.{u}.symm (circleMk x) = Quot.mk boundaryRel x.down := rfl

/-- **The realized simplicial circle is the native circle**: `|Δ[1]/∂Δ[1]| ≃ₜ C_t` at universe
`u`. -/
noncomputable def circleRealHomeoU : |PtSSet.toSSet.obj ptCircle.{u}| ≃ₜ PtCGWH.circle.{u} :=
  circleHomeo.{u}.trans intervalModBoundaryHomeo.{u}

/-- The realized edge coordinate `t` goes to `circleMk ⟨t⟩`. -/
lemma circleRealHomeoU_edge (t : unitInterval) :
    circleRealHomeoU.{u} (edge t) = circleMk.{u} (ULift.up t) := by
  change intervalModBoundaryHomeo (circleHomeo (edge t)) = _
  rw [circleHomeo_edge]
  rfl

/-- The realized basepoint goes to the native basepoint `[∂I]`. -/
lemma circleRealHomeoU_realBase :
    circleRealHomeoU.{u} (PtSSet.realBase ptCircle) = PtCGWH.circle.{u}.pt := by
  change intervalModBoundaryHomeo (circleHomeo (PtSSet.realBase ptCircle)) = _
  rw [circleHomeo_realBase]
  rfl

/-- The realized quotient `|Δ[1]| → |C|` followed by the comparison is `circleMk` after
`|Δ[1]| ≃ₜ I`. -/
lemma circleRealHomeoU_quot (a : |(Δ[1] : SSet.{u})|) :
    circleRealHomeoU.{u} (SSet.toTop.map CircleQuotient.quot a) =
      circleMk.{u} (ULift.up (Spectrum.intervalHomeo.symm a)) := by
  have : SSet.toTop.map CircleQuotient.quot.{u} a = edge (Spectrum.intervalHomeo.symm a) := by
    change _ = SSet.toTop.map CircleQuotient.quot (Spectrum.intervalHomeo (Spectrum.intervalHomeo.symm a))
    rw [Homeomorph.apply_symm_apply]
  rw [this, circleRealHomeoU_edge]

/-! ### Compatibility with the universe-zero comparison -/

lemma realI_eq (a : |(Δ[1] : SSet.{0})|) :
    SimplicialCircleRealization.realI a = ULift.up (Spectrum.intervalHomeo.{0}.symm a) := (rfl)

/-- **At `u = 0` the polymorphic comparison is the universe-zero one.** -/
theorem circleRealHomeoU_zero :
    circleRealHomeoU.{0} = SimplicialCircleRealization.ptCircleRealizationHomeo := by
  ext w
  obtain ⟨a, rfl⟩ := toTop_quot_surjective w
  rw [circleRealHomeoU_quot, SimplicialCircleRealization.ptCircleRealizationHomeo_quot, realI_eq]

/-- On Mathlib's `SSet.S1` (universe `0`), through the realized `circleIsoSSet`, the comparison
is `SimplicialCircleRealization.circleRealizationHomeo`. -/
theorem circleRealHomeoU_zero_S1 (x : SSet.toTop.obj SSet.S1) :
    circleRealHomeoU.{0} (SSet.toTop.map SymSp.circleIsoSSet.hom x) =
      SimplicialCircleRealization.circleRealizationHomeo x := by
  rw [circleRealHomeoU_zero]
  change SimplicialCircleRealization.circleRealizationHomeo (SSet.toTop.map SymSp.circleIsoSSet.inv
    (SSet.toTop.map SymSp.circleIsoSSet.hom x)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  rfl

end StableAdams.SectionedFibrationClassification.RealizedSmashPower
