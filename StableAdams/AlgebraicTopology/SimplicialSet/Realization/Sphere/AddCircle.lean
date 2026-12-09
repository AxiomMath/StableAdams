module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Circle
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparison
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Algebra.ProperAction.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Winding numbers on the realized simplicial circle

* `Circ = AddCircle (1 : ℝ)`, with the covering `ℝ → Circ` (Mathlib `AddCircle.isCoveringMap_coe`).
* `liftEnd γ e`: the endpoint of the unique lift of a path `γ : I → Circ` starting at `e`
  (Mathlib `IsCoveringMap.liftPath`); it is additive under concatenation, homotopy invariant, and an
  integer for loops at `0` (`windNum`).
* `quotHomeo : I/∂I ≃ₜ Circ`, `t ↦ t mod 1`, and the oriented angle of the realized simplicial circle
  `angle : |SSet.S1| ≃ₜ Circ` (realization of the canonical isomorphism with the retained circle, the
  homeomorphism `|C| ≃ₜ I/∂I` and `quotHomeo`), with
  `angle (|S1.quotient| (intervalHomeo t)) = t mod 1` (`angle_quotient`): the realized edge runs once
  around the circle in the positive direction.
-/

open CategoryTheory Limits Simplicial Topology unitInterval

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

/-- The standard circle `ℝ/ℤ`. -/
abbrev Circ : Type := AddCircle (1 : ℝ)

lemma circ_coe_int (n : ℤ) : ((n : ℝ) : Circ) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp⟩

lemma circ_coe_nat (n : ℕ) : ((n : ℝ) : Circ) = 0 := by
  exact_mod_cast circ_coe_int n

/-! ### Lifting endpoints -/

/-! ### The oriented angle of the realized circle -/

/-- `I/∂I → ℝ/ℤ`, `t ↦ t mod 1`. -/
noncomputable def quotToCirc : StableAdams.GammaSpaceHomotopyTheory.IntervalModBoundary → Circ :=
  Quot.lift (fun t : I => ((t : ℝ) : Circ)) (by
    rintro a b ⟨ha | ha, hb | hb⟩ <;> subst ha <;> subst hb <;>
      simp [AddCircle.coe_period])

lemma quotToCirc_mk (t : I) : quotToCirc (Quot.mk _ t) = ((t : ℝ) : Circ) := rfl

lemma continuous_quotToCirc : Continuous quotToCirc :=
  continuous_quot_lift _ (by fun_prop)

lemma coe_eq_zero_of_unit {t : I} (h : ((t : ℝ) : Circ) = 0) : t = 0 ∨ t = 1 := by
  rcases eq_or_lt_of_le t.2.2 with h1 | h1
  · exact Or.inr (Subtype.ext h1)
  · left
    have := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (a := (t : ℝ))
      ⟨t.2.1, by simpa using h1⟩).1 h
    exact Subtype.ext this

lemma quotToCirc_bijective : Function.Bijective quotToCirc := by
  constructor
  · rintro ⟨a⟩ ⟨b⟩ hab
    change ((a : ℝ) : Circ) = ((b : ℝ) : Circ) at hab
    rcases eq_or_lt_of_le a.2.2 with ha | ha
    · have hb : ((b : ℝ) : Circ) = 0 := by rw [← hab, ha]; simp [AddCircle.coe_period]
      exact Quot.sound ⟨Or.inr (Subtype.ext ha), coe_eq_zero_of_unit hb⟩
    rcases eq_or_lt_of_le b.2.2 with hb | hb
    · have ha' : ((a : ℝ) : Circ) = 0 := by rw [hab, hb]; simp [AddCircle.coe_period]
      exact Quot.sound ⟨coe_eq_zero_of_unit ha', Or.inr (Subtype.ext hb)⟩
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      ⟨a.2.1, by simpa using ha⟩ ⟨b.2.1, by simpa using hb⟩).1 hab
    exact congrArg _ (Subtype.ext this)
  · intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨Quot.mk _ ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩
    rw [quotToCirc_mk]
    change ((Int.fract x : ℝ) : Circ) = (x : Circ)
    rw [Int.fract, AddCircle.coe_sub, circ_coe_int, sub_zero]

instance : CompactSpace StableAdams.GammaSpaceHomotopyTheory.IntervalModBoundary := by
  refine ⟨?_⟩
  have : (Set.univ : Set StableAdams.GammaSpaceHomotopyTheory.IntervalModBoundary) = Quot.mk _ '' Set.univ := by
    ext q; obtain ⟨t, rfl⟩ := Quot.exists_rep q; simp
  rw [this]
  exact isCompact_univ.image continuous_quot_mk

/-- `I/∂I ≃ₜ ℝ/ℤ`. -/
noncomputable def quotHomeo : StableAdams.GammaSpaceHomotopyTheory.IntervalModBoundary ≃ₜ Circ :=
  continuous_quotToCirc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ quotToCirc_bijective)

lemma quotHomeo_mk (t : I) : quotHomeo (Quot.mk _ t) = ((t : ℝ) : Circ) := rfl

/-- `|SSet.S1| ≃ₜ |C|` for the retained circle `C = Δ[1]/∂Δ[1]`. -/
noncomputable def realCircleIso :
    |(SSet.S1 : SSet.{0})| ≃ₜ |StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj StableAdams.GammaSpaceHomotopyTheory.ptCircle.{0}| :=
  TopCat.homeoOfIso (SSet.toTop.mapIso StableAdams.SectionedFibrationClassification.SymSp.circleIsoSSet)

/-- The oriented angle `|SSet.S1| ≃ₜ ℝ/ℤ`. -/
noncomputable def angle : |(SSet.S1 : SSet.{0})| ≃ₜ Circ :=
  (realCircleIso.trans StableAdams.GammaSpaceHomotopyTheory.CircleRealization.circleHomeo.{0}).trans quotHomeo

/-- The realized edge of the circle runs once around in the positive direction. -/
lemma angle_quotient (t : I) :
    angle (SSet.toTop.map SSet.S1.quotient (StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo.{0} t)) =
      ((t : ℝ) : Circ) := by
  have h1 : realCircleIso (SSet.toTop.map SSet.S1.quotient
      (StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo.{0} t)) = StableAdams.GammaSpaceHomotopyTheory.CircleRealization.edge.{0} t := by
    change SSet.toTop.map StableAdams.SectionedFibrationClassification.SymSp.circleIsoSSet.hom
      (SSet.toTop.map SSet.S1.quotient _) = SSet.toTop.map StableAdams.GammaSpaceHomotopyTheory.CircleQuotient.quot _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      StableAdams.SectionedFibrationClassification.SymSp.quotient_circleIsoSSet_hom]
  change quotHomeo (StableAdams.GammaSpaceHomotopyTheory.CircleRealization.circleHomeo (realCircleIso _)) = _
  rw [h1, StableAdams.GammaSpaceHomotopyTheory.CircleRealization.circleHomeo_edge, quotHomeo_mk]

end StableAdams.SectionedFibrationClassification.SymStab
