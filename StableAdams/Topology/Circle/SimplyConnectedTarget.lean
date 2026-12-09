module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Circle.WindingNumber
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Circle maps into simply connected targets

A map from the complex unit circle gives a based loop by traversing one
closed period. A based nullhomotopy has equal values at the two period
endpoints, so the checked full-period quotient turns it into a homotopy of
circle maps.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable.ScalarWinding

private def fullPeriodPath {Y : Type*} [TopologicalSpace Y]
    (f : C(Circle, Y)) : Path (f 1) (f 1) where
  toFun t := f (Circle.exp (2 * Real.pi * (t : ℝ)))
  continuous_toFun := f.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  source' := by simp
  target' := by simp

private theorem fullPeriodPath_param {Y : Type*} [TopologicalSpace Y]
    (f : C(Circle, Y)) (t : PeriodInterval) :
    fullPeriodPath f (periodUnitParam t) = f (fullPeriodExp t) := by
  change f (Circle.exp (2 * Real.pi * (periodUnitParam t : ℝ))) =
    f (Circle.exp (t : ℝ))
  congr 1
  congr 1
  change 2 * Real.pi * (t.1 / (2 * Real.pi)) = t.1
  field_simp [show (2 * Real.pi : ℝ) ≠ 0 by positivity]

private def periodProductExp :
    C(unitInterval × PeriodInterval, unitInterval × Circle) :=
  ⟨fun st => (st.1, fullPeriodExp st.2),
    continuous_fst.prodMk (fullPeriodExp.continuous.comp continuous_snd)⟩

private theorem periodProductExp_surjective : Function.Surjective periodProductExp := by
  rintro ⟨s, z⟩
  obtain ⟨t, rfl⟩ := fullPeriodExp_surjective z
  exact ⟨(s, t), rfl⟩

private theorem periodProductExp_isQuotientMap :
    Topology.IsQuotientMap periodProductExp :=
  Topology.IsQuotientMap.of_surjective_continuous
    periodProductExp_surjective periodProductExp.continuous

private def periodHomotopy {Y : Type*} [TopologicalSpace Y]
    {f : C(Circle, Y)}
    (H : (fullPeriodPath f).Homotopy (Path.refl (f 1))) :
    C(unitInterval × PeriodInterval, Y) :=
  ⟨fun st => H (st.1, periodUnitParam st.2),
    H.continuous.comp
      (continuous_fst.prodMk (periodUnitParam.continuous.comp continuous_snd))⟩

private theorem periodHomotopy_endpoints {Y : Type*} [TopologicalSpace Y]
    {f : C(Circle, Y)}
    (H : (fullPeriodPath f).Homotopy (Path.refl (f 1))) (s : unitInterval) :
    periodHomotopy H (s, periodStart) =
      periodHomotopy H (s, periodEnd) := by
  change H (s, periodUnitParam periodStart) =
    H (s, periodUnitParam periodEnd)
  rw [periodUnitParam_start, periodUnitParam_end]
  exact (H.source s).trans (H.target s).symm

private theorem periodHomotopy_factorsThrough {Y : Type*} [TopologicalSpace Y]
    {f : C(Circle, Y)}
    (H : (fullPeriodPath f).Homotopy (Path.refl (f 1))) :
    Function.FactorsThrough (periodHomotopy H) periodProductExp := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  have hs : s = s' := congrArg Prod.fst h
  subst s'
  have ht : fullPeriodExp t = fullPeriodExp t' := congrArg Prod.snd h
  exact factorsThrough_fullPeriodExp_of_endpoints
    (fun u => periodHomotopy H (s, u))
    (periodHomotopy_endpoints H s) ht

/-- A continuous circle map into a simply connected target is homotopic
to the constant map at its value at one. -/
theorem circleMap_homotopic_const_of_simplyConnected
    {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (f : C(Circle, Y)) :
    f.Homotopic (ContinuousMap.const Circle (f 1)) := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic
    (fullPeriodPath f) (Path.refl (f 1))
  let K : C(unitInterval × Circle, Y) :=
    periodProductExp_isQuotientMap.lift (periodHomotopy H)
      (periodHomotopy_factorsThrough H)
  have hK (s : unitInterval) (t : PeriodInterval) :
      K (s, fullPeriodExp t) = periodHomotopy H (s, t) := by
    exact DFunLike.congr_fun
      (periodProductExp_isQuotientMap.lift_comp (periodHomotopy H)
        (periodHomotopy_factorsThrough H)) (s, t)
  refine ⟨{ toContinuousMap := K, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro z
    obtain ⟨t, rfl⟩ := fullPeriodExp_surjective z
    change K (0, fullPeriodExp t) = f (fullPeriodExp t)
    rw [hK]
    change H (0, periodUnitParam t) = f (fullPeriodExp t)
    calc
      H (0, periodUnitParam t) = fullPeriodPath f (periodUnitParam t) :=
        H.toHomotopy.map_zero_left _
      _ = f (fullPeriodExp t) := fullPeriodPath_param f t
  · intro z
    obtain ⟨t, rfl⟩ := fullPeriodExp_surjective z
    change K (1, fullPeriodExp t) = f 1
    rw [hK]
    change H (1, periodUnitParam t) = f 1
    calc
      H (1, periodUnitParam t) = Path.refl (f 1) (periodUnitParam t) :=
        H.toHomotopy.map_one_left _
      _ = f 1 := rfl

/-- A circle map into a simply connected space is homotopic to the
constant map at any prescribed target point. -/
theorem circleMap_homotopic_anyConst_of_simplyConnected
    {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (f : C(Circle, Y)) (y : Y) :
    f.Homotopic (ContinuousMap.const Circle y) :=
  (circleMap_homotopic_const_of_simplyConnected f).trans
    (ContinuousMap.homotopic_const_iff.mpr
      (PathConnectedSpace.joined (f 1) y))

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
