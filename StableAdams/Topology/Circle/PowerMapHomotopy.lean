module

public import StableAdams.Topology.Circle.WindingNumber
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Tactic.Measurability.Init
public import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Circle self-maps are homotopic to integer power maps

The real lifts of two circle maps interpolate linearly when they have the
same endpoint shift. Equality of the endpoint shifts makes the interpolation
periodic, so the checked one-period quotient descends it to a homotopy of
circle maps. In particular every scalar circle loop is homotopic to a power
map `z ↦ z ^ k`.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable.ScalarWinding

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero

/-- Exponentiate the linear interpolation between two real period lifts. -/
private def interpolate (F G : C(PeriodInterval, ℝ)) :
    C(unitInterval × PeriodInterval, Circle) := by
  have ht : Continuous (fun st : unitInterval × PeriodInterval => (st.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hF : Continuous (fun st : unitInterval × PeriodInterval => F st.2) :=
    F.continuous.comp continuous_snd
  have hG : Continuous (fun st : unitInterval × PeriodInterval => G st.2) :=
    G.continuous.comp continuous_snd
  exact ⟨fun st => Circle.exp ((1 - (st.1 : ℝ)) * F st.2 +
      (st.1 : ℝ) * G st.2),
    Circle.exp.continuous.comp ((continuous_const.sub ht).mul hF |>.add (ht.mul hG))⟩

private theorem interpolate_endpoints (F G : C(PeriodInterval, ℝ)) (k : ℤ)
    (hF : F periodEnd = F periodStart + (k : ℝ) * (2 * Real.pi))
    (hG : G periodEnd = G periodStart + (k : ℝ) * (2 * Real.pi))
    (s : unitInterval) :
    interpolate F G (s, periodStart) = interpolate F G (s, periodEnd) := by
  apply (Circle.exp_eq_exp.mpr ⟨k, ?_⟩).symm
  change (1 - (s : ℝ)) * F periodEnd + (s : ℝ) * G periodEnd =
    ((1 - (s : ℝ)) * F periodStart + (s : ℝ) * G periodStart) +
      (k : ℝ) * (2 * Real.pi)
  rw [hF, hG]
  ring

/-- The product of one period with homotopy time maps onto the product of
the circle with homotopy time. -/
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

private theorem interpolate_factorsThrough (F G : C(PeriodInterval, ℝ)) (k : ℤ)
    (hF : F periodEnd = F periodStart + (k : ℝ) * (2 * Real.pi))
    (hG : G periodEnd = G periodStart + (k : ℝ) * (2 * Real.pi)) :
    Function.FactorsThrough (interpolate F G) periodProductExp := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  have hs : s = s' := congrArg Prod.fst h
  subst s'
  have ht : fullPeriodExp t = fullPeriodExp t' := congrArg Prod.snd h
  exact factorsThrough_fullPeriodExp_of_endpoints
    (fun u => interpolate F G (s, u))
    (interpolate_endpoints F G k hF hG s) ht

/-- Two circle maps with real full-period lifts having the same integer
endpoint shift are homotopic. -/
def homotopyOfPeriodLifts (f g : C(Circle, Circle))
    (F G : C(PeriodInterval, ℝ)) (k : ℤ)
    (hf : ∀ t, Circle.exp (F t) = f (fullPeriodExp t))
    (hg : ∀ t, Circle.exp (G t) = g (fullPeriodExp t))
    (hF : F periodEnd = F periodStart + (k : ℝ) * (2 * Real.pi))
    (hG : G periodEnd = G periodStart + (k : ℝ) * (2 * Real.pi)) :
    f.Homotopy g := by
  let H : C(unitInterval × Circle, Circle) :=
    periodProductExp_isQuotientMap.lift (interpolate F G)
      (interpolate_factorsThrough F G k hF hG)
  have hH (s : unitInterval) (t : PeriodInterval) :
      H (s, fullPeriodExp t) = interpolate F G (s, t) := by
    exact DFunLike.congr_fun
      (periodProductExp_isQuotientMap.lift_comp (interpolate F G)
        (interpolate_factorsThrough F G k hF hG)) (s, t)
  refine { toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_ }
  · intro z
    obtain ⟨t, rfl⟩ := fullPeriodExp_surjective z
    change H (0, fullPeriodExp t) = f (fullPeriodExp t)
    rw [hH]
    simpa [interpolate] using hf t
  · intro z
    obtain ⟨t, rfl⟩ := fullPeriodExp_surjective z
    change H (1, fullPeriodExp t) = g (fullPeriodExp t)
    rw [hH]
    simpa [interpolate] using hg t

/-- The scalar loop that raises each point of the complex circle to an
integer power. -/
def powerLoop (k : ℤ) : C(Circle, Circle) :=
  ⟨fun z => z ^ k, by fun_prop⟩

/-- The real lift of the integer power loop on one period. -/
def powerPeriodLift (k : ℤ) : C(PeriodInterval, ℝ) :=
  ⟨fun t => (k : ℝ) * (t : ℝ), continuous_const.mul continuous_subtype_val⟩

@[simp] theorem exp_powerPeriodLift (k : ℤ) (t : PeriodInterval) :
    Circle.exp (powerPeriodLift k t) = powerLoop k (fullPeriodExp t) := by
  change Circle.exp ((k : ℝ) * (t : ℝ)) =
    (Circle.exp (t : ℝ)) ^ k
  exact Circle.exp_intCast_mul (t : ℝ) k

@[simp] theorem powerPeriodLift_endpoint (k : ℤ) :
    powerPeriodLift k periodEnd = powerPeriodLift k periodStart +
      (k : ℝ) * (2 * Real.pi) := by
  simp [powerPeriodLift, periodStart, periodEnd]

/-- Every scalar circle loop is homotopic to one integer power loop. -/
def homotopyPowerLoop (f : C(Circle, Circle)) :
    f.Homotopy (powerLoop (winding f)) :=
  homotopyOfPeriodLifts f (powerLoop (winding f))
    (periodLift f) (powerPeriodLift (winding f)) (winding f)
    (exp_periodLift f) (exp_powerPeriodLift (winding f))
    (periodLift_endpoint f) (powerPeriodLift_endpoint (winding f))

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable.ScalarWinding
