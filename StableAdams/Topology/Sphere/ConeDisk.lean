module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.Topology.Homotopy.Join.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Sphere.Join

@[expose] public section

/-!
# The cone on a unit sphere is the closed unit disk

The second factor of `TopologicalJoin S PUnit.{1}` is a point.  The join therefore
collapses the top of `S × I` and gives an explicit cone with the original sphere
as its bottom.  Radial scaling identifies this cone with the closed disk.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ConeDiskGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A representative of the cone on the unit sphere, scaled into the disk. -/
def radialRepresentative (a :
    (Metric.sphere (0 : E) 1 × unitInterval) × PUnit.{1}) :
    Metric.closedBall (0 : E) 1 := by
  refine ⟨(1 - (a.1.2 : ℝ)) • (a.1.1 : E), ?_⟩
  have hx : ‖(a.1.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp a.1.1.property
  have ht0 : 0 ≤ 1 - (a.1.2 : ℝ) := sub_nonneg.mpr a.1.2.property.2
  apply mem_closedBall_zero_iff.mpr
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, hx, mul_one]
  linarith [a.1.2.property.1]

lemma radialRepresentative_norm (a :
    (Metric.sphere (0 : E) 1 × unitInterval) × PUnit.{1}) :
    ‖(radialRepresentative a : E)‖ = 1 - (a.1.2 : ℝ) := by
  have hx : ‖(a.1.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp a.1.1.property
  have ht0 : 0 ≤ 1 - (a.1.2 : ℝ) := sub_nonneg.mpr a.1.2.property.2
  simp only [radialRepresentative, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht0, hx, mul_one]

lemma radialRepresentative_respects (a b :
    (Metric.sphere (0 : E) 1 × unitInterval) × PUnit.{1})
    (h : TopologicalJoin.Rel _ _ a b) :
    radialRepresentative a = radialRepresentative b := by
  rcases a with ⟨⟨x, t⟩, u⟩
  rcases b with ⟨⟨y, s⟩, v⟩
  obtain ⟨ht, hx, _⟩ := h
  change t = s at ht
  subst s
  change t = 1 ∨ x = y at hx
  apply Subtype.ext
  rcases hx with h1 | hxy
  · simp [radialRepresentative, h1]
  · simp [radialRepresentative, hxy]

lemma continuous_radialRepresentative :
    Continuous (radialRepresentative (E := E)) := by
  apply Continuous.subtype_mk
  change Continuous (fun a :
    (Metric.sphere (0 : E) 1 × unitInterval) × PUnit.{1} =>
      (1 - (a.1.2 : ℝ)) • (a.1.1 : E))
  fun_prop

/-- Radial scaling from the quotient cone to the closed disk. -/
def radialMap : C(TopologicalJoin (Metric.sphere (0 : E) 1) PUnit.{1},
    Metric.closedBall (0 : E) 1) :=
  ⟨TopologicalJoin.lift radialRepresentative radialRepresentative_respects,
    TopologicalJoin.continuous_lift radialRepresentative
      radialRepresentative_respects continuous_radialRepresentative⟩

@[simp] theorem radialMap_mk (x : Metric.sphere (0 : E) 1)
    (t : unitInterval) (u : PUnit.{1}) :
    radialMap (TopologicalJoin.mk x t u) =
      radialRepresentative ((x, t), u) := rfl

/-- Radial scaling is injective on the quotient cone. -/
theorem radialMap_injective : Function.Injective (radialMap (E := E)) := by
  intro z w h
  induction z using Quot.inductionOn with
  | _ a =>
    induction w using Quot.inductionOn with
    | _ b =>
      rcases a with ⟨⟨x, t⟩, u⟩
      rcases b with ⟨⟨y, s⟩, v⟩
      have hval : (1 - (t : ℝ)) • (x : E) =
          (1 - (s : ℝ)) • (y : E) := by
        exact congrArg Subtype.val h
      have hnorm : 1 - (t : ℝ) = 1 - (s : ℝ) := by
        calc
          1 - (t : ℝ) = ‖(radialRepresentative ((x, t), u) : E)‖ :=
            (radialRepresentative_norm ((x, t), u)).symm
          _ = ‖(radialRepresentative ((y, s), v) : E)‖ :=
            congrArg norm (congrArg Subtype.val h)
          _ = 1 - (s : ℝ) := radialRepresentative_norm ((y, s), v)
      have ht : t = s := Subtype.ext (by linarith)
      subst s
      apply Quot.sound
      refine ⟨rfl, ?_, Or.inr (Subsingleton.elim u v)⟩
      by_cases ht1 : t = 1
      · exact Or.inl ht1
      right
      apply Subtype.ext
      have hnonzero : 1 - (t : ℝ) ≠ 0 := by
        have hlt : (t : ℝ) < 1 := (unitInterval.lt_one_iff_ne_one).2 ht1
        linarith
      exact (smul_right_inj hnonzero).mp hval

/-- Radial scaling fills the whole disk. -/
theorem radialMap_surjective
    [Nonempty (Metric.sphere (0 : E) 1)] :
    Function.Surjective (radialMap (E := E)) := by
  intro y
  have hy : ‖(y : E)‖ ≤ 1 := mem_closedBall_zero_iff.mp y.property
  let t : unitInterval := ⟨1 - ‖(y : E)‖,
    ⟨by linarith, by linarith [norm_nonneg (y : E)]⟩⟩
  let x : Metric.sphere (0 : E) 1 :=
    TopologicalJoin.sphereDirection E (y : E)
  refine ⟨TopologicalJoin.mk x t PUnit.unit, ?_⟩
  apply Subtype.ext
  change (1 - (t : ℝ)) • (x : E) = (y : E)
  have hscalar : 1 - (t : ℝ) = ‖(y : E)‖ := by
    dsimp [t]
    ring
  rw [hscalar]
  exact TopologicalJoin.norm_smul_sphereDirection E (y : E)

/-- The cone on a compact nonempty unit sphere is homeomorphic to the unit disk.
The boundary copy is at join time zero and the disk center at time one. -/
def coneDiskHomeomorph
    [Nonempty (Metric.sphere (0 : E) 1)]
    [CompactSpace (Metric.sphere (0 : E) 1)] :
    TopologicalJoin (Metric.sphere (0 : E) 1) PUnit.{1} ≃ₜ
      Metric.closedBall (0 : E) 1 := by
  letI : CompactSpace
      (TopologicalJoin (Metric.sphere (0 : E) 1) PUnit.{1}) :=
    TopologicalJoin.compactSpace
  let e : TopologicalJoin (Metric.sphere (0 : E) 1) PUnit.{1} ≃
      Metric.closedBall (0 : E) 1 :=
    Equiv.ofBijective radialMap ⟨radialMap_injective, radialMap_surjective⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e) radialMap.continuous

@[simp] theorem coneDiskHomeomorph_apply
    [Nonempty (Metric.sphere (0 : E) 1)]
    [CompactSpace (Metric.sphere (0 : E) 1)]
    (z : TopologicalJoin (Metric.sphere (0 : E) 1) PUnit.{1}) :
    coneDiskHomeomorph z = radialMap z := rfl

end StableAdams.SphereKTheory.ConeDiskGeometry
