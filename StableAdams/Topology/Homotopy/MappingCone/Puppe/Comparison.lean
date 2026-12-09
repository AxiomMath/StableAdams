module

public import StableAdams.Topology.Homotopy.MappingCone.Collapse
public import StableAdams.Topology.Homotopy.Join.HopfConstructionNaturality
import Mathlib.Topology.CompactOpen

@[expose] public section

set_option backward.privateInPublic true

/-!
# The point-set Puppe comparison for the mapping-cone quotient

For `f : X → Y`, the iterated cone `Cone (collapse f)` admits a canonical
comparison to `Suspension Y`. On the outer cone over a point of `Cone f`,
the comparison uses the maximum of the inner and outer cylinder heights.
The reverse map sends a suspension cylinder over `y` to the outer cone over
the included point `base f y`. The reverse composite is treated separately.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe

open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The maximum of two closed-unit-interval heights. -/
def maxTime (s t : unitInterval) : unitInterval :=
  ⟨max (s : ℝ) (t : ℝ),
    ⟨le_max_of_le_left s.property.1, max_le s.property.2 t.property.2⟩⟩

private theorem continuous_maxTime :
    Continuous (fun p : unitInterval × unitInterval => maxTime p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : unitInterval × unitInterval =>
    max (p.1 : ℝ) (p.2 : ℝ))
  exact (continuous_subtype_val.comp continuous_fst).max
    (continuous_subtype_val.comp continuous_snd)

@[simp] theorem maxTime_zero_left (t : unitInterval) : maxTime 0 t = t := by
  apply Subtype.ext
  exact max_eq_right t.property.1

@[simp] theorem maxTime_zero_right (t : unitInterval) : maxTime t 0 = t := by
  apply Subtype.ext
  exact max_eq_left t.property.1

@[simp] theorem maxTime_one_left (t : unitInterval) : maxTime 1 t = 1 := by
  apply Subtype.ext
  exact max_eq_left t.property.2

@[simp] theorem maxTime_one_right (t : unitInterval) : maxTime t 1 = 1 := by
  apply Subtype.ext
  exact max_eq_right t.property.2

/-- The comparison's formula on a representative of the first cone and an
outer cone height. -/
def contractionRaw (f : C(X, Y)) [Nonempty X]
    (p : unitInterval × Carrier X Y) : Suspension Y :=
  match p.2 with
  | Sum.inl y => Suspension.mk p.1 y
  | Sum.inr (Sum.inl (x, u)) => Suspension.mk (maxTime u p.1) (f x)
  | Sum.inr (Sum.inr _) => Suspension.mk 1 (f (Classical.choice ‹Nonempty X›))

private theorem continuous_contractionRaw (f : C(X, Y)) [Nonempty X] :
    Continuous (contractionRaw f) := by
  let gBase : unitInterval × Y → Suspension Y :=
    fun p => Suspension.mk p.1 p.2
  let gCylinder : unitInterval × (X × unitInterval) → Suspension Y :=
    fun p => Suspension.mk (maxTime p.2.2 p.1) (f p.2.1)
  let gApex : unitInterval × PUnit → Suspension Y :=
    fun _ => Suspension.mk 1 (f (Classical.choice ‹Nonempty X›))
  have hBase : Continuous gBase :=
    Suspension.continuous_mk
  have hCylinder : Continuous gCylinder := by
    exact Suspension.continuous_mk.comp
      ((continuous_maxTime.comp (continuous_snd.snd.prodMk continuous_fst)).prodMk
        (f.continuous.comp continuous_snd.fst))
  have hApex : Continuous gApex := continuous_const
  have hInner : Continuous (fun p : unitInterval × ((X × unitInterval) ⊕ PUnit) =>
      match p.2 with
      | Sum.inl q => gCylinder (p.1, q)
      | Sum.inr q => gApex (p.1, q)) := by
    have h := (hCylinder.sumElim hApex).comp
      (Homeomorph.prodSumDistrib : unitInterval ×
        ((X × unitInterval) ⊕ PUnit) ≃ₜ
          (unitInterval × (X × unitInterval)) ⊕ (unitInterval × PUnit)).continuous
    convert h using 1
    funext p
    rcases p with ⟨t, q | q⟩ <;> rfl
  have hOuter : Continuous (fun p : unitInterval × Carrier X Y =>
      match p.2 with
      | Sum.inl y => gBase (p.1, y)
      | Sum.inr q => (fun p : unitInterval × ((X × unitInterval) ⊕ PUnit) =>
          match p.2 with
          | Sum.inl r => gCylinder (p.1, r)
          | Sum.inr r => gApex (p.1, r)) (p.1, q)) := by
    have h := (hBase.sumElim hInner).comp
      (Homeomorph.prodSumDistrib : unitInterval × Carrier X Y ≃ₜ
        (unitInterval × Y) ⊕
          (unitInterval × ((X × unitInterval) ⊕ PUnit))).continuous
    have heq : (fun p : unitInterval × Carrier X Y =>
        match p.2 with
        | Sum.inl y => gBase (p.1, y)
        | Sum.inr q => (fun p : unitInterval × ((X × unitInterval) ⊕ PUnit) =>
            match p.2 with
            | Sum.inl r => gCylinder (p.1, r)
            | Sum.inr r => gApex (p.1, r)) (p.1, q)) =
        (Sum.elim gBase (fun p : unitInterval × ((X × unitInterval) ⊕ PUnit) =>
          match p.2 with
          | Sum.inl r => gCylinder (p.1, r)
          | Sum.inr r => gApex (p.1, r))) ∘
          (Homeomorph.prodSumDistrib : unitInterval × Carrier X Y ≃ₜ
            (unitInterval × Y) ⊕
              (unitInterval × ((X × unitInterval) ⊕ PUnit))) := by
      funext p
      rcases p with ⟨t, y | q⟩ <;> rfl
    exact heq.symm ▸ h
  have heq : contractionRaw f = (fun p : unitInterval × Carrier X Y =>
      match p.2 with
      | Sum.inl y => gBase (p.1, y)
      | Sum.inr q => (fun p : unitInterval × ((X × unitInterval) ⊕ PUnit) =>
          match p.2 with
          | Sum.inl r => gCylinder (p.1, r)
          | Sum.inr r => gApex (p.1, r)) (p.1, q)) := by
    funext p
    rcases p with ⟨t, y | q⟩
    · rfl
    · rcases q with r | r <;> rfl
  rw [heq]
  exact hOuter

private theorem contractionRaw_respects (f : C(X, Y)) [Nonempty X]
    (t : unitInterval) (a b : Carrier X Y) (h : Rel f a b) :
    contractionRaw f (t, a) = contractionRaw f (t, b) := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · change Suspension.mk t (f x) = Suspension.mk (maxTime 0 t) (f x)
    rw [maxTime_zero_left]
  · change Suspension.mk (maxTime 1 t) (f x) =
      Suspension.mk 1 (f (Classical.choice ‹Nonempty X›))
    rw [maxTime_one_left]
    exact Suspension.mk_one _ _

/-- The nullhomotopy of `Suspension.map f ∘ collapse f`, jointly continuous in
the outer height and the point of the first cone. -/
def contractionValue (f : C(X, Y)) [Nonempty X]
    (p : unitInterval × Space f) : Suspension Y :=
  Quot.lift (fun a => contractionRaw f (p.1, a))
    (contractionRaw_respects f p.1) p.2

private theorem continuous_contractionValue (f : C(X, Y)) [Nonempty X] :
    Continuous (contractionValue f) := by
  have hq : Topology.IsQuotientMap
      (fun a : Carrier X Y => (Quot.mk (Rel f) a : Space f)) :=
    isQuotientMap_quot_mk
  apply hq.continuous_lift_prod_right
  exact continuous_contractionRaw f

/-- The nullhomotopy written with cone points before the outer height. -/
def contraction (f : C(X, Y)) [Nonempty X] :
    C(Space f × unitInterval, Suspension Y) :=
  ⟨fun p => contractionValue f (p.2, p.1),
    (continuous_contractionValue f).comp (continuous_snd.prodMk continuous_fst)⟩

@[simp] theorem contraction_base (f : C(X, Y)) [Nonempty X]
    (y : Y) (t : unitInterval) :
    contraction f (base f y, t) = Suspension.mk t y := rfl

@[simp] theorem contraction_cylinder (f : C(X, Y)) [Nonempty X]
    (x : X) (s t : unitInterval) :
    contraction f (cylinder f (x, s), t) =
      Suspension.mk (maxTime s t) (f x) := rfl

@[simp] theorem contraction_apex (f : C(X, Y)) [Nonempty X]
    (t : unitInterval) :
    contraction f (apex f, t) =
      Suspension.mk 1 (f (Classical.choice ‹Nonempty X›)) := rfl

/-- At outer height zero the contraction is the suspension of the original
attaching map applied to the first collapse. -/
theorem contraction_zero (f : C(X, Y)) [Nonempty X] (z : Space f) :
    contraction f (z, 0) = Suspension.map f (collapse f z) := by
  induction z using Quot.inductionOn with
  | _ raw =>
    rcases raw with y | q
    · change contraction f (base f y, 0) =
        Suspension.map f (collapse f (base f y))
      rw [contraction_base, collapse_base f y (Classical.choice ‹Nonempty X›)]
      rw [Suspension.map_mk]
      exact Suspension.mk_zero _ _
    · rcases q with ⟨x, s⟩ | q
      · change contraction f (cylinder f (x, s), 0) =
          Suspension.map f (collapse f (cylinder f (x, s)))
        simp
      · cases q
        change contraction f (apex f, 0) =
          Suspension.map f (collapse f (apex f))
        rw [contraction_apex, collapse_apex f (Classical.choice ‹Nonempty X›)]
        rw [Suspension.map_mk]

theorem contraction_one (f : C(X, Y)) [Nonempty X] (z : Space f) :
    contraction f (z, 1) =
      Suspension.mk 1 (f (Classical.choice ‹Nonempty X›)) := by
  induction z using Quot.inductionOn with
  | _ raw =>
    rcases raw with y | q
    · change contraction f (base f y, 1) = _
      rw [contraction_base]
      exact Suspension.mk_one _ _
    · rcases q with ⟨x, s⟩ | q
      · change contraction f (cylinder f (x, s), 1) = _
        rw [contraction_cylinder, maxTime_one_right]
        exact Suspension.mk_one _ _
      · cases q
        rfl

/-- The canonical map from the iterated mapping cone to the suspension of the
original target. -/
def toSuspension (f : C(X, Y)) [Nonempty X] :
    C(Space (collapse f), Suspension Y) :=
  lift (collapse f) (Suspension.map f) (contraction f)
    (Suspension.mk 1 (f (Classical.choice ‹Nonempty X›)))
    (fun z => (contraction_zero f z).symm)
    (contraction_one f)

@[simp] theorem toSuspension_base (f : C(X, Y)) [Nonempty X]
    (z : Suspension X) :
    toSuspension f (base (collapse f) z) = Suspension.map f z := rfl

@[simp] theorem toSuspension_cylinder (f : C(X, Y)) [Nonempty X]
    (z : Space f) (t : unitInterval) :
    toSuspension f (cylinder (collapse f) (z, t)) = contraction f (z, t) := rfl

/-- The section's formula on the suspension cylinder. -/
def sectionRaw (f : C(X, Y)) [Nonempty X]
    (p : unitInterval × Y) : Space (collapse f) :=
  cylinder (collapse f) (base f p.2, p.1)

private theorem continuous_sectionRaw (f : C(X, Y)) [Nonempty X] :
    Continuous (sectionRaw f) :=
  (cylinder (collapse f)).continuous.comp
    ((base f).continuous.comp continuous_snd |>.prodMk continuous_fst)

private theorem sectionRaw_zero (f : C(X, Y)) [Nonempty X] (y y' : Y) :
    sectionRaw f (0, y) = sectionRaw f (0, y') := by
  change cylinder (collapse f) (base f y, 0) =
    cylinder (collapse f) (base f y', 0)
  rw [← base_eq_cylinder_zero (collapse f) (base f y),
      ← base_eq_cylinder_zero (collapse f) (base f y')]
  rw [collapse_base f y (Classical.choice ‹Nonempty X›),
      collapse_base f y' (Classical.choice ‹Nonempty X›)]

private theorem sectionRaw_one (f : C(X, Y)) [Nonempty X] (y y' : Y) :
    sectionRaw f (1, y) = sectionRaw f (1, y') := by
  change cylinder (collapse f) (base f y, 1) =
    cylinder (collapse f) (base f y', 1)
  rw [cylinder_one_eq_apex, cylinder_one_eq_apex]

private theorem sectionRaw_respects (f : C(X, Y)) [Nonempty X]
    (a b : unitInterval × Y) (h : Suspension.Rel Y a b) :
    sectionRaw f a = sectionRaw f b := by
  rcases h with ⟨ht, hz | ho | hy⟩
  · rw [show a = (0, a.2) from Prod.ext hz rfl,
        show b = (0, b.2) from Prod.ext (ht.symm.trans hz) rfl]
    exact sectionRaw_zero f a.2 b.2
  · rw [show a = (1, a.2) from Prod.ext ho rfl,
        show b = (1, b.2) from Prod.ext (ht.symm.trans ho) rfl]
    exact sectionRaw_one f a.2 b.2
  · exact congrArg (sectionRaw f) (Prod.ext ht hy)

/-- The continuous map induced by the outer cone over the original target. -/
def fromSuspension (f : C(X, Y)) [Nonempty X] :
    C(Suspension Y, Space (collapse f)) :=
  ⟨Suspension.lift (sectionRaw f) (sectionRaw_respects f),
    Suspension.continuous_lift (sectionRaw f) (sectionRaw_respects f)
      (continuous_sectionRaw f)⟩

@[simp] theorem fromSuspension_mk (f : C(X, Y)) [Nonempty X]
    (t : unitInterval) (y : Y) :
    fromSuspension f (Suspension.mk t y) =
      cylinder (collapse f) (base f y, t) := rfl

/-- The comparison followed by its section is literally the identity on the
suspension, before passing to homotopy classes or K₀. -/
theorem toSuspension_fromSuspension (f : C(X, Y)) [Nonempty X]
    (z : Suspension Y) :
    toSuspension f (fromSuspension f z) = z := by
  rcases Suspension.exists_rep z with ⟨t, y, rfl⟩
  simp

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe
