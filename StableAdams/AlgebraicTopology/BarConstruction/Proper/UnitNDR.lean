module

public import StableAdams.Topology.Homotopy.Cofibration.NDRCoordinateUnion
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# NDR data for the unit of the circle and of a discrete group

* Discrete case: `u(1) = 0`, `u(h) = 1` otherwise, with the constant identity homotopy
  (`ndrUnitDiscrete`).
* Circle case `T = Circle`, with the inverse angle coordinate `α = arg` and `a = 1` (so the arc
  of radius `2a = 2 < π` about `1`): `u(z) = min(1, |α z| / a)`, cutoff
  `χ(z) = clamp(3 - 2|α z|)` (equal to `1` for `|α| ≤ 1 = a` and `0` for `|α| ≥ 3/2 = 3a/2`,
  piecewise linear in between), and deformation `F(z, t) = exp(i (1 - t χ(z)) α(z))`, which is the
  identity where `χ = 0`. These are the record's data in the weak convention
  (`circleWeakNDR`: `F(z, 1) = 1` whenever `u z < 1`); the regular NDR data of
  `StableAdams.ArithmeticFractureSquare.NDR.NDRPair` are obtained by the standard rescaling `t ↦ min(1, t / u)`
  (`ndrUnitCircle`). The function `|α|` is globally continuous on the circle
  (`|arg z| = arccos (re z)`), so `u` needs no pasting; the deformation is pasted from the open
  set where `arg` is continuous and the open set `|α| > 3/2` where it is the identity.
-/

open unitInterval Set Topology Complex StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Bar

/-! ### Discrete groups -/

section Discrete

variable (G : Type*) [TopologicalSpace G] [DiscreteTopology G] [One G]

/-- **The unit NDR data of a discrete group**: `u(1) = 0`, `u = 1` elsewhere, `h` constant. -/
def ndrUnitDiscrete : NDRPair ({1} : Set G) := by
  classical
  exact
  { u := ⟨fun g => if g = 1 then 0 else 1, continuous_of_discreteTopology⟩
    h := ContinuousMap.fst
    preimage_zero := by
      ext g
      by_cases hg : g = 1 <;> simp [hg]
    h_zero := fun _ => rfl
    h_fix := fun _ _ _ => rfl
    h_mem := fun g t h1 _ => by
      by_cases hg : g = 1
      · exact hg
      · simp [hg] at h1 }

end Discrete

/-! ### The circle -/

section Circle

/-- `|α z|`, the absolute inverse angle coordinate. -/
def absArg (z : Circle) : ℝ := |arg (z : ℂ)|

theorem absArg_eq_arccos (z : Circle) : absArg z = Real.arccos (z : ℂ).re := by
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have hc : Real.cos (arg (z : ℂ)) = (z : ℂ).re := by
    rw [cos_arg hz, Circle.norm_coe, div_one]
  rw [absArg, ← hc, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (abs_arg_le_pi _)]

theorem continuous_absArg : Continuous absArg := by
  have : absArg = fun z : Circle => Real.arccos (z : ℂ).re := funext absArg_eq_arccos
  rw [this]
  exact Real.continuous_arccos.comp (Complex.continuous_re.comp continuous_subtype_val)

theorem absArg_eq_zero_iff (z : Circle) : absArg z = 0 ↔ z = 1 := by
  rw [absArg, abs_eq_zero, Circle.arg_eq_zero]

/-- The zero-set function `u(z) = min(1, |α z|)`. -/
def circleU : C(Circle, I) := ⟨fun z => projI (absArg z), continuous_projI.comp continuous_absArg⟩

/-- The cutoff `χ(z) = clamp(3 - 2|α z|)`. -/
def circleChi (z : Circle) : I := projI (3 - 2 * absArg z)

theorem continuous_circleChi : Continuous circleChi :=
  continuous_projI.comp (continuous_const.sub (continuous_const.mul continuous_absArg))

theorem circleChi_eq_zero {z : Circle} (hz : 3 / 2 ≤ absArg z) : circleChi z = 0 :=
  StableAdams.ArithmeticFractureSquare.Telescope.projI_of_nonpos (by linarith)

theorem circleChi_eq_one {z : Circle} (hz : absArg z ≤ 1) : circleChi z = 1 :=
  StableAdams.ArithmeticFractureSquare.Telescope.projI_of_one_le (by linarith)

/-- The deformation `F(z, t) = exp(i (1 - t χ(z)) α(z))`. -/
def circleF (q : Circle × I) : Circle :=
  Circle.exp ((1 - (q.2 : ℝ) * circleChi q.1) * arg (q.1 : ℂ))

theorem circleF_of_chi_zero {q : Circle × I} (h : circleChi q.1 = 0) : circleF q = q.1 := by
  simp [circleF, h, Circle.exp_arg]

theorem continuous_circleF : Continuous circleF := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : absArg q.1 < Real.pi
  · -- `arg` is continuous at points other than `-1`.
    have hs : ((q.1 : Circle) : ℂ) ∈ slitPlane := by
      rw [mem_slitPlane_iff_arg]
      refine ⟨fun h => ?_, Circle.coe_ne_zero _⟩
      rw [absArg, h, abs_of_pos Real.pi_pos] at hq
      exact lt_irrefl _ hq
    have harg : ContinuousAt (fun p : Circle × I => arg ((p.1 : Circle) : ℂ)) q :=
      (continuousAt_arg hs).comp (f := fun p : Circle × I => ((p.1 : Circle) : ℂ))
        (continuous_subtype_val.comp continuous_fst).continuousAt
    have hlin : ContinuousAt (fun p : Circle × I =>
        (1 - (p.2 : ℝ) * circleChi p.1) * arg ((p.1 : Circle) : ℂ)) q :=
      ((continuous_const.sub ((continuous_subtype_val.comp continuous_snd).mul
        (continuous_subtype_val.comp (continuous_circleChi.comp continuous_fst)))).continuousAt).mul
        harg
    exact Circle.exp.continuous.continuousAt.comp hlin
  · -- near `-1` the cutoff vanishes and `F` is the projection.
    have hO : IsOpen {p : Circle × I | 3 / 2 < absArg p.1} :=
      isOpen_lt continuous_const (continuous_absArg.comp continuous_fst)
    have hmem : q ∈ {p : Circle × I | 3 / 2 < absArg p.1} := by
      have : (3 : ℝ) / 2 < Real.pi := by linarith [Real.two_le_pi]
      change 3 / 2 < absArg q.1
      linarith [not_lt.1 hq]
    have heq : circleF =ᶠ[𝓝 q] Prod.fst := by
      filter_upwards [hO.mem_nhds hmem] with p hp
      exact circleF_of_chi_zero (circleChi_eq_zero (le_of_lt hp))
    exact (continuous_fst.continuousAt).congr heq.symm

/-- **The record's circle NDR data**, in the weak convention. -/
def circleWeakNDR : WeakNDR ({1} : Set Circle) where
  u := circleU
  h := ⟨circleF, continuous_circleF⟩
  preimage_zero := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, circleU, ContinuousMap.coe_mk]
    constructor
    · intro h
      have h' : ((projI (absArg z) : I) : ℝ) = 0 := congrArg Subtype.val h
      rw [projI, Set.coe_projIcc] at h'
      have hle : absArg z ≤ 0 := by
        have hm := le_max_right (0 : ℝ) (min 1 (absArg z))
        rw [h', min_le_iff] at hm
        rcases hm with hm | hm
        · norm_num at hm
        · exact hm
      exact (absArg_eq_zero_iff z).1 (le_antisymm hle (abs_nonneg _))
    · rintro rfl
      rw [(absArg_eq_zero_iff 1).2 rfl, projI_zero]
  h_zero := fun z => by simp [circleF, Circle.exp_arg]
  h_fix := fun a ha t => by
    rw [mem_singleton_iff] at ha
    subst ha
    simp [circleF]
  h_one := fun z hz => by
    have hlt : absArg z < 1 := by
      by_contra hge
      rw [not_lt] at hge
      have : circleU z = 1 := StableAdams.ArithmeticFractureSquare.Telescope.projI_of_one_le hge
      exact absurd hz (by rw [this]; exact lt_irrefl _)
    change circleF (z, 1) = 1
    simp [circleF, circleChi_eq_one hlt.le]

/-- **The regular unit NDR data of the circle**, from the record's data by rescaling time. -/
def ndrUnitCircle : NDRPair ({1} : Set Circle) := circleWeakNDR.toNDR

end Circle

end StableAdams.ArithmeticFractureSquare.Bar
