module

public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# A closed-period quotient model of the complex circle

The exponential maps one closed period onto `Circle`, with exactly its two
endpoints identified. A continuous endpoint-matched map on this interval
therefore descends to a continuous map on the circle.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero

open Set

/-- One closed period of real arguments. -/
abbrev PeriodInterval : Type := Set.Icc (0 : ℝ) (2 * Real.pi)

/-- Start of the closed period. -/
def periodStart : PeriodInterval := ⟨0, by constructor <;> nlinarith [Real.pi_pos]⟩

/-- End of the closed period. -/
def periodEnd : PeriodInterval :=
  ⟨2 * Real.pi, by constructor <;> nlinarith [Real.pi_pos]⟩

/-- The full-period map into the complex unit circle. -/
def fullPeriodExp : C(PeriodInterval, Circle) :=
  ⟨fun t => Circle.exp t.1, Circle.exp.continuous.comp continuous_subtype_val⟩

@[simp] theorem fullPeriodExp_start : fullPeriodExp periodStart = 1 := by
  exact Circle.exp_zero

@[simp] theorem fullPeriodExp_end : fullPeriodExp periodEnd = 1 := by
  exact Circle.exp_two_pi

/-- The full-period exponential is onto the circle. -/
theorem fullPeriodExp_surjective : Function.Surjective fullPeriodExp := by
  have himage : Circle.exp '' Set.Icc (0 : ℝ) (2 * Real.pi) = Set.univ := by
    simpa using (Circle.periodic_exp.image_Icc
      (by positivity : 0 < 2 * Real.pi) 0).trans Circle.exp_surjective.range_eq
  intro z
  obtain ⟨t, ht, rfl⟩ : z ∈ Circle.exp '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
    rw [himage]
    trivial
  exact ⟨⟨t, ht⟩, rfl⟩

/-- The compact full-period exponential is a quotient map. -/
theorem fullPeriodExp_isQuotientMap : Topology.IsQuotientMap fullPeriodExp :=
  Topology.IsQuotientMap.of_surjective_continuous
    fullPeriodExp_surjective fullPeriodExp.continuous

/-- The only nontrivial fiber of the full-period exponential is its endpoint pair. -/
theorem fullPeriodExp_eq_iff (s t : PeriodInterval)
    (h : fullPeriodExp s = fullPeriodExp t) :
    s = t ∨ (s = periodStart ∧ t = periodEnd) ∨
      (s = periodEnd ∧ t = periodStart) := by
  change Circle.exp s.1 = Circle.exp t.1 at h
  have hinj : Set.InjOn Circle.exp (Set.Ico (0 : ℝ) (2 * Real.pi)) :=
    Circle.exp_injOn_Ico (by simp)
  by_cases hs : s.1 < 2 * Real.pi
  · by_cases ht : t.1 < 2 * Real.pi
    · left
      apply Subtype.ext
      exact hinj ⟨s.property.1, hs⟩ ⟨t.property.1, ht⟩ h
    · have htend : t = periodEnd := by
        apply Subtype.ext
        exact le_antisymm t.property.2 (le_of_not_gt ht)
      have hsstart : s = periodStart := by
        apply Subtype.ext
        apply hinj ⟨s.property.1, hs⟩ ⟨le_rfl, by positivity⟩
        simpa [htend, periodEnd] using h
      exact Or.inr (Or.inl ⟨hsstart, htend⟩)
  · have hsend : s = periodEnd := by
      apply Subtype.ext
      exact le_antisymm s.property.2 (le_of_not_gt hs)
    by_cases ht : t.1 < 2 * Real.pi
    · have htstart : t = periodStart := by
        apply Subtype.ext
        apply hinj ⟨t.property.1, ht⟩ ⟨le_rfl, by positivity⟩
        simpa [hsend, periodEnd] using h.symm
      exact Or.inr (Or.inr ⟨hsend, htstart⟩)
    · have htend : t = periodEnd := by
        apply Subtype.ext
        exact le_antisymm t.property.2 (le_of_not_gt ht)
      exact Or.inl (hsend.trans htend.symm)

/-- Endpoint equality is precisely the condition for a function on the
closed period to factor through the circle. -/
theorem factorsThrough_fullPeriodExp_of_endpoints {Y : Type*}
    (g : PeriodInterval → Y) (h : g periodStart = g periodEnd) :
    Function.FactorsThrough g fullPeriodExp := by
  intro s t hst
  rcases fullPeriodExp_eq_iff s t hst with hsame | hse | hes
  · exact congrArg g hsame
  · rw [hse.1, hse.2]
    exact h
  · rw [hes.1, hes.2]
    exact h.symm

/-- A continuous endpoint-matched interval map descends continuously to
`Circle`. -/
def descendFullPeriod {Y : Type*} [TopologicalSpace Y]
    (g : C(PeriodInterval, Y)) (h : g periodStart = g periodEnd) : C(Circle, Y) :=
  fullPeriodExp_isQuotientMap.lift g
    (factorsThrough_fullPeriodExp_of_endpoints g h)

@[simp] theorem descendFullPeriod_comp {Y : Type*} [TopologicalSpace Y]
    (g : C(PeriodInterval, Y)) (h : g periodStart = g periodEnd) :
    (descendFullPeriod g h).comp fullPeriodExp = g :=
  fullPeriodExp_isQuotientMap.lift_comp g
    (factorsThrough_fullPeriodExp_of_endpoints g h)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero
